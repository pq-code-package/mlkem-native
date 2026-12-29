# Copyright (c) The mlkem-native project authors
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

# Reproducible builds of libmlkem.so.
#
# The library for a given target is byte-identical no matter which machine
# builds it. See README.md in this directory.
{ system ? builtins.currentSystem
, src ? ../..
}:
let
  importNixpkgs = { rev, sha256 }: system: import
    (builtins.fetchTarball {
      url = "https://github.com/NixOS/nixpkgs/archive/${rev}.tar.gz";
      inherit sha256;
    })
    {
      inherit system;
      # By default, nixpkgs reads both from the user's home directory.
      config = { };
      overlays = [ ];
    };

  # The compilers of the binaries verified in
  # https://github.com/hol-light-family/nativity. These are `pkgs-2405` and
  # `pkgs-2605` in nix/legacy/default.nix, pinned separately so that an update
  # there does not change these libraries.
  import2405 = importNixpkgs {
    rev = "b134951a4c9f3c995fd7be05f3243f8ecd65d798";
    sha256 = "0zydsqiaz8qi4zd63zsb2gij2p614cgkcaisnk11wjy3nmiq0x1s";
  };
  pkgs = import2405 system;
  pkgs-2605 = importNixpkgs
    {
      rev = "c508844df6c28fa6dabc1b6af70f3ccbd65c5201";
      sha256 = "1qna2ba5v8vg2hbw1kvylgajfwmiv83mx3jwfplwblzlgimhvvp9";
    }
    system;
  inherit (pkgs) lib;

  # The directories of the source that the build needs.
  copySource = lib.concatMapStrings
    (dir: ''
      mkdir -p ${dirOf dir}
      cp -r ${builtins.path { path = src + "/${dir}"; name = baseNameOf dir; }} ${dir}
    '') [ "mlkem" "examples/monolithic_build_multilevel" ];

  # GNU binutils and glibc for a target supported by nixpkgs.
  gnuTarget = { system, triple, buildPackages, cflags, objdumpFlags ? "" }:
    let
      bintools = buildPackages.binutils-unwrapped;
      targetPrefix = bintools.targetPrefix or "";
      prefix = "${bintools}/bin/${targetPrefix}";
      # Headers are data: take the target's own package from the binary cache,
      # even if this machine cannot run or build packages for the target.
      libc = (import2405 system).glibc.dev;
    in
    {
      inherit triple buildPackages cflags libc prefix targetPrefix;
      libcIncludes = [ "include" ];
      ld = "${prefix}ld -z relro -z now";
      as = "${prefix}as";
      objdump = "${prefix}objdump --wide ${objdumpFlags}";
      toolchains = { inherit clang17 gcc12; };
    };

  targets = {
    x86_64 = gnuTarget {
      system = "x86_64-linux";
      triple = "x86_64-unknown-linux-gnu";
      buildPackages = pkgs.pkgsCross.gnu64.buildPackages;
      cflags = "-fno-stack-protector";
      objdumpFlags = "-M intel";
    };
    aarch64 = gnuTarget {
      system = "aarch64-linux";
      triple = "aarch64-unknown-linux-gnu";
      buildPackages = pkgs.pkgsCross.aarch64-multiplatform.buildPackages;
      cflags = "-fstack-protector-strong --param ssp-buffer-size=4";
    };
    rv32im = rec {
      triple = "riscv32-linux-musl";
      cflags = "-march=rv32im -mabi=ilp32 -mno-relax -fno-stack-protector";
      # nixpkgs has no cached libc for this target. Zig ships musl headers.
      libc = "${pkgs-2605.zig_0_16}/lib/zig/libc/include";
      libcIncludes = [ "riscv32-linux-musl" "generic-musl" "riscv-linux-any" "any-linux-any" ];
      ld = "${pkgs-2605.llvmPackages_21.lld}/bin/ld.lld";
      as = "${(clang21 { inherit triple; }).command} ${cflags} -c";
      objdump = "${pkgs-2605.llvmPackages_21.llvm}/bin/llvm-objdump";
      toolchains = { inherit clang21; };
    };
  };

  # Use the compilers without the nixpkgs wrapper. The wrapper adds flags that
  # change the generated code and an rpath that names the build directory, and
  # both depend on the nixpkgs release and the shell.
  clang = llvmPackages: version: cflags: target:
    let cc = llvmPackages.clang-unwrapped; in
    rec {
      inherit cflags;
      headers = "${cc.lib}/lib/clang/${version}";
      includes = [ "include" ];
      command = "${cc}/bin/clang -target ${target.triple} -resource-dir ${headers}";
    };
  clang17 = clang pkgs.llvmPackages_17 "17" "-fwrapv";
  clang21 = clang pkgs-2605.llvmPackages_21 "21" "";
  gcc12 = target:
    let cc = target.buildPackages.gcc12.cc; in
    {
      headers = "${cc}/lib/gcc/${target.triple}/${cc.version}";
      includes = [ "include" "include-fixed" ];
      cflags = "-fno-strict-overflow";
      command = "${cc}/bin/${target.targetPrefix}gcc -B${target.prefix}";
    };

  build = targetName: target: ccName: toolchain: opt:
    let
      cc = toolchain target;
      name = "libmlkem-${targetName}-${ccName}-${opt}";
      isystem = root: lib.concatMapStringsSep " " (dir: "-isystem ${root}/${dir}");
    in
    pkgs.stdenvNoCC.mkDerivation {
      inherit name;
      nativeBuildInputs = [ pkgs.python3 ];
      unpackPhase = ''
        runHook preUnpack
        mkdir source
        cd source
        ${copySource}
        chmod -R u+w .
        runHook postUnpack
      '';
      dontConfigure = true;
      # Do not strip, patch, or otherwise touch the linked library.
      dontFixup = true;

      # At -O3, Clang generates different code without -g, so -g is
      # part of the configuration. The prefix maps keep host paths out of the
      # debug information.
      buildPhase = ''
        runHook preBuild
        root=$(pwd -P)
        example=examples/monolithic_build_multilevel
        ${cc.command} -std=c99 -${opt} -fomit-frame-pointer -g -gdwarf-4 -fPIC \
          ${cc.cflags} ${target.cflags} \
          -nostdinc ${isystem cc.headers cc.includes} \
          ${isystem target.libc target.libcIncludes} \
          -fdebug-prefix-map=$root=. \
          -fdebug-prefix-map=${target.libc}=/libc \
          -fdebug-prefix-map=${cc.headers}=/cc \
          -I$example/mlkem_native -c $example/mlkem_native_all.c -o libmlkem.o
        ${target.ld} -shared -Bsymbolic -soname libmlkem.so \
          --version-script=${./libmlkem.map} --no-undefined-version \
          libmlkem.o -o libmlkem.so
        if grep -aqF "$root" libmlkem.so; then
          echo "libmlkem.so contains the build directory $root" >&2
          exit 1
        fi
        python3 ${./disassemble.py} --title "${name}/libmlkem.so" \
          --objdump "${target.objdump}" --as "${target.as}" \
          --cpp "${cc.command} -E" libmlkem.so libmlkem.S
        runHook postBuild
      '';
      installPhase = ''
        runHook preInstall
        install -D -m 444 -t $out libmlkem.so libmlkem.S
        runHook postInstall
      '';
      # The output must not contain store paths, which differ between machines.
      allowedReferences = [ ];
    };

  builds = lib.mapAttrs
    (targetName: target: lib.mapAttrs
      (ccName: toolchain: lib.genAttrs [ "O1" "O3" "Os" ]
        (build targetName target ccName toolchain))
      target.toolchains)
    targets;

  # Whether this machine can download the compiler. It has to build a GCC cross
  # compiler from source, but not one for its own architecture.
  isCached = targetName: ccName:
    lib.hasPrefix "clang" ccName || system == "${targetName}-linux";

  # Selected builds in one tree, with a SHA256SUMS file to compare machines.
  collect = name: select: pkgs.runCommand name { } (''
    mkdir $out
  '' + lib.concatStrings (lib.concatLists (lib.mapAttrsToList
    (t: byCc: lib.concatLists (lib.mapAttrsToList
      (c: lib.mapAttrsToList
        (o: drv: "install -D -m 444 -t $out/${t}/${c}/${o} ${drv}/*\n"))
      (lib.filterAttrs (c: _: select t c) byCc)))
    builds)) + ''
    cd $out
    find . -name 'libmlkem.*' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS
  '');
in
builds // {
  all = collect "libmlkem-all" (_: _: true);
  # The same builds on every machine, without a compiler built from source
  clang = collect "libmlkem-clang" (_: lib.hasPrefix "clang");
  # Every build that this machine can do without building a compiler
  cached = collect "libmlkem-cached" isCached;

  # The paths of all builds in the trees above
  variants = lib.concatLists (lib.mapAttrsToList
    (t: byCc: lib.concatLists (lib.mapAttrsToList
      (c: byOpt: map (o: "${t}/${c}/${o}") (lib.attrNames byOpt))
      byCc))
    builds);
}
