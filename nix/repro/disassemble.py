#!/usr/bin/env python3
# Copyright (c) The mlkem-native project authors
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

"""Write a shared library as one assembly file that assembles to its bytes.

The assembly covers the library as loaded at address 0, from its first section
up to the end of its code and .rodata. This leaves out the ELF header, which
depends on the size of the debug information. Code is written as instructions,
everything else as data. The script assembles the result and fails if a single
byte differs.

An instruction is written as raw bytes, with the disassembly as a comment, if
the assembler would encode it differently or if it refers to an address
outside of the code and data above, such as the global offset table. RISC-V
forms an address with two instructions. Both keep their numbers, and a comment
at the second one names the address.
"""

import argparse
import re
import shlex
import struct
import subprocess
import sys
import tempfile
from collections import namedtuple
from pathlib import Path

SHT_NOBITS, SHF_ALLOC, SHF_EXECINSTR, PT_LOAD = 8, 2, 4, 1
STT_OBJECT, STT_FUNC = 1, 2
MACHINES = {62: "x86_64", 183: "aarch64", 243: "riscv32"}
# The size of the code in front of the first entry of .plt
PLT_HEADER = {"x86_64": 16, "aarch64": 32, "riscv32": 32}

Section = namedtuple("Section", "name type flags addr offset size link")
Symbol = namedtuple("Symbol", "name type section value")
Range = namedtuple("Range", "start stop name is_code")


class Elf:
    """The parts of a little-endian ELF file that this script needs."""

    def __init__(self, data):
        self.data = data
        wide = data[4] == 2
        self.machine = MACHINES[self.unpack("<H", 18)[0]]
        phoff, shoff = self.unpack("<QQ" if wide else "<II", 32 if wide else 28)
        phsize, phnum, shsize, shnum, shstrndx = self.unpack("<5H", 54 if wide else 42)

        raw = [
            self.unpack("<IIQQQQI" if wide else "<7I", shoff + i * shsize)
            for i in range(shnum)
        ]
        names = raw[shstrndx][4]
        self.sections = [Section(self.string(names + s[0]), *s[1:]) for s in raw]

        self.segments = []
        for i in range(phnum):
            p = self.unpack("<IIQQQQ" if wide else "<5I", phoff + i * phsize)
            if wide:
                kind, _, offset, addr, _, size = p
            else:
                kind, offset, addr, _, size = p
            if kind == PT_LOAD:
                self.segments.append((addr, data[offset : offset + size]))

        sections = {s.name: s for s in self.sections}
        self.symbols = []
        if ".symtab" in sections:
            self.symbols = self.read_symbols(sections[".symtab"], wide)

        # The stubs that call imported functions have no symbol. They are in
        # the order of their relocations.
        if ".rela.plt" in sections:
            table = sections[".rela.plt"]
            imports = self.read_symbols(self.sections[table.link], wide)
            size, fmt, shift = (24, "<QQ", 32) if wide else (12, "<II", 8)
            stub = sections[".plt"].addr + PLT_HEADER[self.machine]
            for at in range(table.offset, table.offset + table.size, size):
                name = imports[self.unpack(fmt, at)[1] >> shift].name
                self.symbols.append(Symbol(f"{name}_plt", STT_FUNC, 1, stub))
                stub += 16

    def read_symbols(self, table, wide):
        strings = self.sections[table.link].offset
        symbols = []
        for at in range(table.offset, table.offset + table.size, 24 if wide else 16):
            if wide:
                name, info, _, section, value = self.unpack("<IBBHQ", at)
            else:
                name, value, _, info, _, section = self.unpack("<IIIBBH", at)
            symbols.append(
                Symbol(self.string(strings + name), info & 15, section, value)
            )
        return symbols

    def unpack(self, fmt, at):
        return struct.unpack_from(fmt, self.data, at)

    def string(self, at):
        return self.data[at : self.data.index(b"\0", at)].decode()

    def image(self, end):
        """The bytes from address 0 to `end`, as loaded."""
        image = bytearray(end)
        for addr, content in self.segments:
            content = content[: max(end - addr, 0)]
            image[addr : addr + len(content)] = content
        return bytes(image)

    def text(self):
        """The .text section of an object, which must not need a linker."""
        if any(s.name in (".rel.text", ".rela.text") for s in self.sections):
            sys.exit("The assembly has relocations")
        text = next(s for s in self.sections if s.name == ".text")
        return self.data[text.offset : text.offset + text.size]


def disassemble(objdump, path, sections):
    """Return the size and text of each instruction, by address."""
    command = [*objdump, "-d", *(f"--section={name}" for name in sections), path]
    output = subprocess.run(command, check=True, capture_output=True, text=True).stdout
    instructions = {}
    for line in output.splitlines():
        m = re.match(
            r"\s*([0-9a-f]+):\s+((?:[0-9a-f]{2,8} )*[0-9a-f]{2,8})\s*\t(.*)", line
        )
        if m:
            size = len(m[2].replace(" ", "")) // 2
            instructions[int(m[1], 16)] = size, " ".join(m[3].split())
    return instructions


def symbolize(machine, text, label):
    """Replace the address that an instruction refers to by a label.

    `label` maps an address to a label, or to None if it is not covered.
    Return None if the instruction has to be written as raw bytes."""
    if machine == "x86_64":
        m = re.search(r"\[rip[+-]0x[0-9a-f]+\](.*?) *# ([0-9a-f]+)\b", text)
        if m:
            target = label(int(m[2], 16))
            return target and f"{text[: m.start()]}[rip+{target}]{m[1]}"
        branch = re.match(r"(j\w+|call) ([0-9a-f]+) <", text)
    elif machine == "aarch64":
        # ADRP depends on the address at which the library is loaded.
        if text.startswith("adrp "):
            return None
        text = text.split(" //")[0]
        branch = re.match(
            r"(b|bl|b\.\w+|cbn?z \w+,|tbn?z \w+, #\d+,|adr \w+,) ([0-9a-f]+) <", text
        )
    else:
        branch = re.match(r"((?:jal|j|b\w+)(?: \w+,)*) (0x[0-9a-f]+) <", text)
        if not branch:
            text = re.sub(r" <[^>]*>$", "", text.split(" #")[0])
    if branch:
        target = label(int(branch[2], 16))
        return target and f"{branch[1]} {target}"
    return None if "<" in text else text


def data_lines(content):
    whole = len(content) & ~7
    for i in range(0, whole, 8):
        value = int.from_bytes(content[i : i + 8], "little")
        yield f"        .quad 0x{value:016x}"
    if content[whole:]:
        yield "        .byte " + ", ".join(f"0x{b:02x}" for b in content[whole:])


class Listing:
    def __init__(self, elf, objdump, path):
        self.sections = sorted(
            Range(s.addr, s.addr + s.size, s.name, bool(s.flags & SHF_EXECINSTR))
            for s in elf.sections
            if s.flags & SHF_ALLOC and s.type != SHT_NOBITS and s.size
        )
        code = [s for s in self.sections if s.is_code]
        self.end = max(
            s.stop for s in self.sections if s.is_code or s.name.startswith(".rodata")
        )
        self.sections = [s for s in self.sections if s.start < self.end]
        self.start = self.sections[0].start
        self.image = elf.image(self.end)
        self.instructions = disassemble(objdump, path, [s.name for s in code])

        self.names = {}
        seen = set()
        for addr, name in sorted(
            {
                (s.value, s.name)
                for s in elf.symbols
                if s.section and s.type in (STT_OBJECT, STT_FUNC)
            }
        ):
            # Static symbols of different parameter sets can share a name.
            unique = f"{name}_{addr:x}" if name in seen else name
            self.names.setdefault(addr, []).append(unique)
            seen.add(name)

        # Addresses without a symbol that some instruction refers to
        self.targets = set()

        def label(addr):
            in_code = any(s.start <= addr < s.stop for s in code)
            if not self.start <= addr < self.end or (
                in_code and addr not in self.instructions
            ):
                return None
            self.targets.add(addr)
            return self.labels(addr)[0]

        self.texts = {
            addr: symbolize(elf.machine, text, label)
            for addr, (_, text) in self.instructions.items()
        }
        if elf.machine == "riscv32":
            self.name_address_pairs(label)
        # Instructions to write as bytes
        self.raw = {addr for addr, text in self.texts.items() if text is None}

    def name_address_pairs(self, label):
        """Add a comment to each instruction that completes an address.

        AUIPC puts the upper part in a register. Follow the register up to the
        next branch or branch target."""
        upper = {}
        for addr, (_, text) in sorted(self.instructions.items()):
            if self.labels(addr):
                upper = {}
            if m := re.match(r"auipc (\w+), (0x[0-9a-f]+)$", text):
                upper[m[1]] = addr + (int(m[2], 16) << 12)
                continue
            m = re.search(r"(?P<offset>-?0x[0-9a-f]+)?\((?P<base>\w+)\)", text)
            m = m or re.match(r"addi \w+, (?P<base>\w+), (?P<offset>-?\w+)$", text)
            # The disassembler leaves out an offset of zero.
            m = m or re.match(
                r"jal?r (?:\w+, )?(?P<base>\w+)(?P<offset>)(?: <|$)", text
            )
            if m and m["base"] in upper:
                target = (upper[m["base"]] + int(m["offset"] or "0", 16)) & 0xFFFFFFFF
                self.texts[addr] += f"  // {label(target) or hex(target)}"
            if re.match(r"(b|j|ret|tail)", text):
                upper = {}
            elif not re.match(r"s[bhw] ", text):
                upper.pop(text.split(",")[0].split(" ")[-1], None)

    def labels(self, addr):
        if addr in self.names:
            return self.names[addr]
        return [f"L_{addr:x}"] if addr in self.targets else []

    def data(self, start, stop):
        inner = {a for a in {*self.names, *self.targets} if start < a < stop}
        cuts = [start, *sorted(inner), stop]
        for a, b in zip(cuts, cuts[1:]):
            yield from (f"{name}:" for name in self.labels(a))
            yield from data_lines(self.image[a:b])

    def lines(self, before=lambda addr: []):
        """Yield each line with the address of its instruction, if any.

        `before` returns additional lines to put before an instruction and its
        labels."""
        at = self.start
        for section in self.sections:
            if at < section.start:
                yield f"\n// 0x{at:x}: padding", None
                yield from ((line, None) for line in self.data(at, section.start))
            yield f"\n// 0x{section.start:x}: {section.name}", None
            at = section.start
            while at < section.stop:
                if at not in self.instructions:
                    # Data, or padding that the disassembler skips
                    after = [a for a in self.instructions if at < a < section.stop]
                    stop = min(after, default=section.stop)
                    yield from ((line, None) for line in self.data(at, stop))
                    at = stop
                    continue
                size, text = self.instructions[at]
                if at in self.names:
                    yield "", None
                yield from ((line, None) for line in before(at))
                yield from ((f"{name}:", None) for name in self.labels(at))
                if at in self.raw:
                    content = ", ".join(
                        f"0x{b:02x}" for b in self.image[at : at + size]
                    )
                    yield f"        .byte {content}  // {text}", at
                else:
                    yield f"        {self.texts[at]}", at
                at += size


def assemble(assembler, source):
    """Return the assembled object, or the numbers of the lines with errors."""
    with tempfile.TemporaryDirectory() as directory:
        asm, obj = Path(directory, "image.s"), Path(directory, "image.o")
        asm.write_text(source, encoding="utf-8")
        result = subprocess.run(
            [*assembler, "-o", str(obj), str(asm)],
            capture_output=True,
            text=True,
            check=False,
        )
        if result.returncode == 0:
            return Elf(obj.read_bytes()), []
        errors = re.findall(
            r"image\.s:(\d+):(?:\d+:)? *(?:fatal )?error", result.stderr, re.I
        )
        if not errors:
            sys.exit(result.stderr)
        return None, [int(e) for e in errors]


def find_raw(listing, assembler, header):
    """Find the instructions that the assembler would encode differently."""

    def attempt(before):
        source, addresses = list(header), [None] * len(header)
        for line, addr in listing.lines(before):
            source.append(re.sub(r" *//.*", "", line).strip("\n"))
            addresses.append(addr)
        obj, errors = assemble(assembler, "\n".join(source) + "\n")
        wrong = set()
        for number in errors:
            # The error is in this line, or `.org` found that the instruction
            # before it is too long.
            known = [a for a in addresses[:number] if a is not None]
            wrong.update(known[-1:])
        if errors and not wrong - listing.raw:
            sys.exit(f"Cannot assemble the disassembly: errors in lines {errors}")
        return obj, wrong

    # Fix each instruction to its address, so that a different encoding of one
    # does not move the others. Fill gaps with a byte other than zero, which
    # could be mistaken for the end of an instruction.
    def pinned(addr):
        return [f"        .org 0x{addr - listing.start:x}, 0xcc"]

    def wrong_bytes(obj):
        text = obj.text()
        for addr, (size, _) in listing.instructions.items():
            at = addr - listing.start
            if text[at : at + size] != listing.image[addr : addr + size]:
                yield addr

    # Without fixed addresses, the assembler can choose a shorter jump than the
    # compiler did. Mark each instruction to find those of a different length.
    def marked(addr):
        return [f"at_{addr:x}:"]

    def wrong_length(obj):
        marks = {
            int(s.name[3:], 16): s.value
            for s in obj.symbols
            if re.fullmatch(r"at_[0-9a-f]+", s.name)
        }
        for addr, (size, _) in listing.instructions.items():
            if addr + size in marks and marks[addr + size] - marks[addr] != size:
                yield addr

    for before, check in ((pinned, wrong_bytes), (marked, wrong_length)):
        while True:
            obj, wrong = attempt(before)
            if obj:
                wrong = set(check(obj))
            if not wrong - listing.raw:
                break
            listing.raw |= wrong


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--objdump", type=shlex.split, required=True)
    parser.add_argument("--as", dest="assembler", type=shlex.split, required=True)
    parser.add_argument("--cpp", type=shlex.split, required=True)
    parser.add_argument("--title", required=True)
    parser.add_argument("library")
    parser.add_argument("output")
    args = parser.parse_args()

    elf = Elf(Path(args.library).read_bytes())
    listing = Listing(elf, args.objdump, args.library)
    header = [".intel_syntax noprefix"] if elf.machine == "x86_64" else []
    header.append("        .text")
    find_raw(listing, args.assembler, header)

    intro = f"""\
// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Disassembly of {args.title}.
//
// Generated by nix/repro/disassemble.py. This file assembles to the bytes of
// the library from address 0x{listing.start:x} to 0x{listing.end:x}, as loaded at address 0x0.
// Instructions that refer to addresses outside of that range, or that the
// assembler would encode differently, are given as bytes.
"""
    if elf.machine == "riscv32":
        intro += """\
// Two instructions together form an address, as for a call. The comment at the
// second one names it.
"""
    footer = '\n        .section .note.GNU-stack,"",%progbits\n'
    lines = [line for line, _ in listing.lines()]
    Path(args.output).write_text(
        "\n".join([intro, *header, *lines, footer]), encoding="utf-8"
    )

    # Check the file as written, independently of the steps above.
    preprocessed = subprocess.run(
        [*args.cpp, args.output], check=True, capture_output=True, text=True
    ).stdout
    obj, errors = assemble(args.assembler, preprocessed)
    if errors:
        sys.exit(f"Cannot assemble {args.output}: errors in lines {errors}")
    text = obj.text()
    expected = listing.image[listing.start :]
    if text != expected:
        at = next(
            (i for i, (a, b) in enumerate(zip(text, expected)) if a != b),
            min(len(text), len(expected)),
        )
        sys.exit(
            f"{args.output} assembles to {len(text)} bytes instead of {len(expected)}, "
            f"and first differs from {args.library} at 0x{listing.start + at:x}"
        )
    print(
        f"{args.output}: {len(listing.instructions)} instructions, "
        f"{len(listing.raw)} of them as bytes"
    )


if __name__ == "__main__":
    main()
