(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Inverse number-theoretic transform.                                       *)
(* ========================================================================= *)

(* This file proves that the RV32 routine computes the inverse NTT of the polynomial `a` in place,
   including the scaling of the C reference, with the output in
   [-1664, 1664].
   `MLKEM_INTT_CORE_CORRECT` proves the result for the code between the register
   save and restore.
   `MLKEM_INTT_SUBROUTINE_CORRECT` proves the same result for a normal call to the
   complete function: it starts at the function entry, returns to the
   caller, restores the stack pointer, and preserves the required registers.
   `MLKEM_INTT_SUBROUTINE_SAFE` proves that the function accesses only the
   permitted memory and that its instruction and memory-access trace does
   not depend on the coefficients.

   The trace theorem assumes that RV32 `MUL` and `MULH` have
   operand-independent latency. The model therefore emits no
   microarchitectural timing event for either instruction. *)

needs "s2n_bignum/riscv/proofs/base.ml";;

(**** print_literal_from_elf "riscv32/mlkem/mlkem_intt_rv32im_asm.o";;
 ****)

let mlkem_intt_mc = define_assert_from_elf
  "mlkem_intt_mc"
  "riscv32/mlkem/mlkem_intt_rv32im_asm.o"
(*** BYTECODE START ***)
[
  0xfd010113;       (* riscv_ADDI SP SP (word 4294967248) *)
  0x00812023;       (* riscv_SW S0 SP (word 0) *)
  0x00912223;       (* riscv_SW S1 SP (word 4) *)
  0x01212423;       (* riscv_SW S2 SP (word 8) *)
  0x01312623;       (* riscv_SW S3 SP (word 12) *)
  0x01412823;       (* riscv_SW S4 SP (word 16) *)
  0x01512a23;       (* riscv_SW S5 SP (word 20) *)
  0x01612c23;       (* riscv_SW S6 SP (word 24) *)
  0x01712e23;       (* riscv_SW S7 SP (word 28) *)
  0x03812023;       (* riscv_SW S8 SP (word 32) *)
  0x03912223;       (* riscv_SW S9 SP (word 36) *)
  0x03a12423;       (* riscv_SW S10 SP (word 40) *)
  0x03b12623;       (* riscv_SW S11 SP (word 44) *)
  0x0d0102b7;       (* riscv_LUI T0 (word 218169344) *)
  0x0013b3b7;       (* riscv_LUI T2 (word 1290240) *)
  0xfb738393;       (* riscv_ADDI T2 T2 (word 4294967223) *)
  0x00050e93;       (* riscv_ADDI T4 A0 (word 0) *)
  0x20050e13;       (* riscv_ADDI T3 A0 (word 512) *)
  0x000e9403;       (* riscv_LH S0 T4 (word 0) *)
  0x004e9483;       (* riscv_LH S1 T4 (word 4) *)
  0x008e9903;       (* riscv_LH S2 T4 (word 8) *)
  0x00ce9983;       (* riscv_LH S3 T4 (word 12) *)
  0x010e9a03;       (* riscv_LH S4 T4 (word 16) *)
  0x014e9a83;       (* riscv_LH S5 T4 (word 20) *)
  0x018e9b03;       (* riscv_LH S6 T4 (word 24) *)
  0x01ce9b83;       (* riscv_LH S7 T4 (word 28) *)
  0x020e9c03;       (* riscv_LH S8 T4 (word 32) *)
  0x024e9c83;       (* riscv_LH S9 T4 (word 36) *)
  0x028e9d03;       (* riscv_LH S10 T4 (word 40) *)
  0x02ce9d83;       (* riscv_LH S11 T4 (word 44) *)
  0x030e9703;       (* riscv_LH A4 T4 (word 48) *)
  0x034e9783;       (* riscv_LH A5 T4 (word 52) *)
  0x038e9803;       (* riscv_LH A6 T4 (word 56) *)
  0x03ce9883;       (* riscv_LH A7 T4 (word 60) *)
  0x0005a603;       (* riscv_LW A2 A1 (word 0) *)
  0x408486b3;       (* riscv_SUB A3 S1 S0 *)
  0x00940433;       (* riscv_ADD S0 S0 S1 *)
  0x02c684b3;       (* riscv_MUL S1 A3 A2 *)
  0x4104d493;       (* riscv_SRAI S1 S1 16 *)
  0x00848493;       (* riscv_ADDI S1 S1 (word 8) *)
  0x025494b3;       (* riscv_MULH S1 S1 T0 *)
  0x0045a603;       (* riscv_LW A2 A1 (word 4) *)
  0x412986b3;       (* riscv_SUB A3 S3 S2 *)
  0x01390933;       (* riscv_ADD S2 S2 S3 *)
  0x02c689b3;       (* riscv_MUL S3 A3 A2 *)
  0x4109d993;       (* riscv_SRAI S3 S3 16 *)
  0x00898993;       (* riscv_ADDI S3 S3 (word 8) *)
  0x025999b3;       (* riscv_MULH S3 S3 T0 *)
  0x0085a603;       (* riscv_LW A2 A1 (word 8) *)
  0x414a86b3;       (* riscv_SUB A3 S5 S4 *)
  0x015a0a33;       (* riscv_ADD S4 S4 S5 *)
  0x02c68ab3;       (* riscv_MUL S5 A3 A2 *)
  0x410ada93;       (* riscv_SRAI S5 S5 16 *)
  0x008a8a93;       (* riscv_ADDI S5 S5 (word 8) *)
  0x025a9ab3;       (* riscv_MULH S5 S5 T0 *)
  0x00c5a603;       (* riscv_LW A2 A1 (word 12) *)
  0x416b86b3;       (* riscv_SUB A3 S7 S6 *)
  0x017b0b33;       (* riscv_ADD S6 S6 S7 *)
  0x02c68bb3;       (* riscv_MUL S7 A3 A2 *)
  0x410bdb93;       (* riscv_SRAI S7 S7 16 *)
  0x008b8b93;       (* riscv_ADDI S7 S7 (word 8) *)
  0x025b9bb3;       (* riscv_MULH S7 S7 T0 *)
  0x0105a603;       (* riscv_LW A2 A1 (word 16) *)
  0x418c86b3;       (* riscv_SUB A3 S9 S8 *)
  0x019c0c33;       (* riscv_ADD S8 S8 S9 *)
  0x02c68cb3;       (* riscv_MUL S9 A3 A2 *)
  0x410cdc93;       (* riscv_SRAI S9 S9 16 *)
  0x008c8c93;       (* riscv_ADDI S9 S9 (word 8) *)
  0x025c9cb3;       (* riscv_MULH S9 S9 T0 *)
  0x0145a603;       (* riscv_LW A2 A1 (word 20) *)
  0x41ad86b3;       (* riscv_SUB A3 S11 S10 *)
  0x01bd0d33;       (* riscv_ADD S10 S10 S11 *)
  0x02c68db3;       (* riscv_MUL S11 A3 A2 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x0185a603;       (* riscv_LW A2 A1 (word 24) *)
  0x40e786b3;       (* riscv_SUB A3 A5 A4 *)
  0x00f70733;       (* riscv_ADD A4 A4 A5 *)
  0x02c687b3;       (* riscv_MUL A5 A3 A2 *)
  0x4107d793;       (* riscv_SRAI A5 A5 16 *)
  0x00878793;       (* riscv_ADDI A5 A5 (word 8) *)
  0x025797b3;       (* riscv_MULH A5 A5 T0 *)
  0x01c5a603;       (* riscv_LW A2 A1 (word 28) *)
  0x410886b3;       (* riscv_SUB A3 A7 A6 *)
  0x01180833;       (* riscv_ADD A6 A6 A7 *)
  0x02c688b3;       (* riscv_MUL A7 A3 A2 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x0205a603;       (* riscv_LW A2 A1 (word 32) *)
  0x408906b3;       (* riscv_SUB A3 S2 S0 *)
  0x01240433;       (* riscv_ADD S0 S0 S2 *)
  0x02c68933;       (* riscv_MUL S2 A3 A2 *)
  0x41095913;       (* riscv_SRAI S2 S2 16 *)
  0x00890913;       (* riscv_ADDI S2 S2 (word 8) *)
  0x02591933;       (* riscv_MULH S2 S2 T0 *)
  0x409986b3;       (* riscv_SUB A3 S3 S1 *)
  0x013484b3;       (* riscv_ADD S1 S1 S3 *)
  0x02c689b3;       (* riscv_MUL S3 A3 A2 *)
  0x4109d993;       (* riscv_SRAI S3 S3 16 *)
  0x00898993;       (* riscv_ADDI S3 S3 (word 8) *)
  0x025999b3;       (* riscv_MULH S3 S3 T0 *)
  0x0245a603;       (* riscv_LW A2 A1 (word 36) *)
  0x414b06b3;       (* riscv_SUB A3 S6 S4 *)
  0x016a0a33;       (* riscv_ADD S4 S4 S6 *)
  0x02c68b33;       (* riscv_MUL S6 A3 A2 *)
  0x410b5b13;       (* riscv_SRAI S6 S6 16 *)
  0x008b0b13;       (* riscv_ADDI S6 S6 (word 8) *)
  0x025b1b33;       (* riscv_MULH S6 S6 T0 *)
  0x415b86b3;       (* riscv_SUB A3 S7 S5 *)
  0x017a8ab3;       (* riscv_ADD S5 S5 S7 *)
  0x02c68bb3;       (* riscv_MUL S7 A3 A2 *)
  0x410bdb93;       (* riscv_SRAI S7 S7 16 *)
  0x008b8b93;       (* riscv_ADDI S7 S7 (word 8) *)
  0x025b9bb3;       (* riscv_MULH S7 S7 T0 *)
  0x0285a603;       (* riscv_LW A2 A1 (word 40) *)
  0x418d06b3;       (* riscv_SUB A3 S10 S8 *)
  0x01ac0c33;       (* riscv_ADD S8 S8 S10 *)
  0x02c68d33;       (* riscv_MUL S10 A3 A2 *)
  0x410d5d13;       (* riscv_SRAI S10 S10 16 *)
  0x008d0d13;       (* riscv_ADDI S10 S10 (word 8) *)
  0x025d1d33;       (* riscv_MULH S10 S10 T0 *)
  0x419d86b3;       (* riscv_SUB A3 S11 S9 *)
  0x01bc8cb3;       (* riscv_ADD S9 S9 S11 *)
  0x02c68db3;       (* riscv_MUL S11 A3 A2 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x02c5a603;       (* riscv_LW A2 A1 (word 44) *)
  0x40e806b3;       (* riscv_SUB A3 A6 A4 *)
  0x01070733;       (* riscv_ADD A4 A4 A6 *)
  0x02c68833;       (* riscv_MUL A6 A3 A2 *)
  0x41085813;       (* riscv_SRAI A6 A6 16 *)
  0x00880813;       (* riscv_ADDI A6 A6 (word 8) *)
  0x02581833;       (* riscv_MULH A6 A6 T0 *)
  0x40f886b3;       (* riscv_SUB A3 A7 A5 *)
  0x011787b3;       (* riscv_ADD A5 A5 A7 *)
  0x02c688b3;       (* riscv_MUL A7 A3 A2 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x0305a603;       (* riscv_LW A2 A1 (word 48) *)
  0x408a06b3;       (* riscv_SUB A3 S4 S0 *)
  0x01440433;       (* riscv_ADD S0 S0 S4 *)
  0x02c68a33;       (* riscv_MUL S4 A3 A2 *)
  0x410a5a13;       (* riscv_SRAI S4 S4 16 *)
  0x008a0a13;       (* riscv_ADDI S4 S4 (word 8) *)
  0x025a1a33;       (* riscv_MULH S4 S4 T0 *)
  0x409a86b3;       (* riscv_SUB A3 S5 S1 *)
  0x015484b3;       (* riscv_ADD S1 S1 S5 *)
  0x02c68ab3;       (* riscv_MUL S5 A3 A2 *)
  0x410ada93;       (* riscv_SRAI S5 S5 16 *)
  0x008a8a93;       (* riscv_ADDI S5 S5 (word 8) *)
  0x025a9ab3;       (* riscv_MULH S5 S5 T0 *)
  0x412b06b3;       (* riscv_SUB A3 S6 S2 *)
  0x01690933;       (* riscv_ADD S2 S2 S6 *)
  0x02c68b33;       (* riscv_MUL S6 A3 A2 *)
  0x410b5b13;       (* riscv_SRAI S6 S6 16 *)
  0x008b0b13;       (* riscv_ADDI S6 S6 (word 8) *)
  0x025b1b33;       (* riscv_MULH S6 S6 T0 *)
  0x413b86b3;       (* riscv_SUB A3 S7 S3 *)
  0x017989b3;       (* riscv_ADD S3 S3 S7 *)
  0x02c68bb3;       (* riscv_MUL S7 A3 A2 *)
  0x410bdb93;       (* riscv_SRAI S7 S7 16 *)
  0x008b8b93;       (* riscv_ADDI S7 S7 (word 8) *)
  0x025b9bb3;       (* riscv_MULH S7 S7 T0 *)
  0x0345a603;       (* riscv_LW A2 A1 (word 52) *)
  0x418706b3;       (* riscv_SUB A3 A4 S8 *)
  0x00ec0c33;       (* riscv_ADD S8 S8 A4 *)
  0x02c68733;       (* riscv_MUL A4 A3 A2 *)
  0x41075713;       (* riscv_SRAI A4 A4 16 *)
  0x00870713;       (* riscv_ADDI A4 A4 (word 8) *)
  0x02571733;       (* riscv_MULH A4 A4 T0 *)
  0x419786b3;       (* riscv_SUB A3 A5 S9 *)
  0x00fc8cb3;       (* riscv_ADD S9 S9 A5 *)
  0x02c687b3;       (* riscv_MUL A5 A3 A2 *)
  0x4107d793;       (* riscv_SRAI A5 A5 16 *)
  0x00878793;       (* riscv_ADDI A5 A5 (word 8) *)
  0x025797b3;       (* riscv_MULH A5 A5 T0 *)
  0x41a806b3;       (* riscv_SUB A3 A6 S10 *)
  0x010d0d33;       (* riscv_ADD S10 S10 A6 *)
  0x02c68833;       (* riscv_MUL A6 A3 A2 *)
  0x41085813;       (* riscv_SRAI A6 A6 16 *)
  0x00880813;       (* riscv_ADDI A6 A6 (word 8) *)
  0x02581833;       (* riscv_MULH A6 A6 T0 *)
  0x41b886b3;       (* riscv_SUB A3 A7 S11 *)
  0x011d8db3;       (* riscv_ADD S11 S11 A7 *)
  0x02c688b3;       (* riscv_MUL A7 A3 A2 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x0385a603;       (* riscv_LW A2 A1 (word 56) *)
  0x408c06b3;       (* riscv_SUB A3 S8 S0 *)
  0x01840433;       (* riscv_ADD S0 S0 S8 *)
  0x02c68c33;       (* riscv_MUL S8 A3 A2 *)
  0x410c5c13;       (* riscv_SRAI S8 S8 16 *)
  0x008c0c13;       (* riscv_ADDI S8 S8 (word 8) *)
  0x025c1c33;       (* riscv_MULH S8 S8 T0 *)
  0x409c86b3;       (* riscv_SUB A3 S9 S1 *)
  0x019484b3;       (* riscv_ADD S1 S1 S9 *)
  0x02c68cb3;       (* riscv_MUL S9 A3 A2 *)
  0x410cdc93;       (* riscv_SRAI S9 S9 16 *)
  0x008c8c93;       (* riscv_ADDI S9 S9 (word 8) *)
  0x025c9cb3;       (* riscv_MULH S9 S9 T0 *)
  0x412d06b3;       (* riscv_SUB A3 S10 S2 *)
  0x01a90933;       (* riscv_ADD S2 S2 S10 *)
  0x02c68d33;       (* riscv_MUL S10 A3 A2 *)
  0x410d5d13;       (* riscv_SRAI S10 S10 16 *)
  0x008d0d13;       (* riscv_ADDI S10 S10 (word 8) *)
  0x025d1d33;       (* riscv_MULH S10 S10 T0 *)
  0x413d86b3;       (* riscv_SUB A3 S11 S3 *)
  0x01b989b3;       (* riscv_ADD S3 S3 S11 *)
  0x02c68db3;       (* riscv_MUL S11 A3 A2 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x414706b3;       (* riscv_SUB A3 A4 S4 *)
  0x00ea0a33;       (* riscv_ADD S4 S4 A4 *)
  0x02c68733;       (* riscv_MUL A4 A3 A2 *)
  0x41075713;       (* riscv_SRAI A4 A4 16 *)
  0x00870713;       (* riscv_ADDI A4 A4 (word 8) *)
  0x02571733;       (* riscv_MULH A4 A4 T0 *)
  0x415786b3;       (* riscv_SUB A3 A5 S5 *)
  0x00fa8ab3;       (* riscv_ADD S5 S5 A5 *)
  0x02c687b3;       (* riscv_MUL A5 A3 A2 *)
  0x4107d793;       (* riscv_SRAI A5 A5 16 *)
  0x00878793;       (* riscv_ADDI A5 A5 (word 8) *)
  0x025797b3;       (* riscv_MULH A5 A5 T0 *)
  0x416806b3;       (* riscv_SUB A3 A6 S6 *)
  0x010b0b33;       (* riscv_ADD S6 S6 A6 *)
  0x02c68833;       (* riscv_MUL A6 A3 A2 *)
  0x41085813;       (* riscv_SRAI A6 A6 16 *)
  0x00880813;       (* riscv_ADDI A6 A6 (word 8) *)
  0x02581833;       (* riscv_MULH A6 A6 T0 *)
  0x417886b3;       (* riscv_SUB A3 A7 S7 *)
  0x011b8bb3;       (* riscv_ADD S7 S7 A7 *)
  0x02c688b3;       (* riscv_MUL A7 A3 A2 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x02740433;       (* riscv_MUL S0 S0 T2 *)
  0x41045413;       (* riscv_SRAI S0 S0 16 *)
  0x00840413;       (* riscv_ADDI S0 S0 (word 8) *)
  0x02541433;       (* riscv_MULH S0 S0 T0 *)
  0x008e9023;       (* riscv_SH S0 T4 (word 0) *)
  0x009e9223;       (* riscv_SH S1 T4 (word 4) *)
  0x012e9423;       (* riscv_SH S2 T4 (word 8) *)
  0x013e9623;       (* riscv_SH S3 T4 (word 12) *)
  0x014e9823;       (* riscv_SH S4 T4 (word 16) *)
  0x015e9a23;       (* riscv_SH S5 T4 (word 20) *)
  0x016e9c23;       (* riscv_SH S6 T4 (word 24) *)
  0x017e9e23;       (* riscv_SH S7 T4 (word 28) *)
  0x038e9023;       (* riscv_SH S8 T4 (word 32) *)
  0x039e9223;       (* riscv_SH S9 T4 (word 36) *)
  0x03ae9423;       (* riscv_SH S10 T4 (word 40) *)
  0x03be9623;       (* riscv_SH S11 T4 (word 44) *)
  0x02ee9823;       (* riscv_SH A4 T4 (word 48) *)
  0x02fe9a23;       (* riscv_SH A5 T4 (word 52) *)
  0x030e9c23;       (* riscv_SH A6 T4 (word 56) *)
  0x031e9e23;       (* riscv_SH A7 T4 (word 60) *)
  0x002e9403;       (* riscv_LH S0 T4 (word 2) *)
  0x006e9483;       (* riscv_LH S1 T4 (word 6) *)
  0x00ae9903;       (* riscv_LH S2 T4 (word 10) *)
  0x00ee9983;       (* riscv_LH S3 T4 (word 14) *)
  0x012e9a03;       (* riscv_LH S4 T4 (word 18) *)
  0x016e9a83;       (* riscv_LH S5 T4 (word 22) *)
  0x01ae9b03;       (* riscv_LH S6 T4 (word 26) *)
  0x01ee9b83;       (* riscv_LH S7 T4 (word 30) *)
  0x022e9c03;       (* riscv_LH S8 T4 (word 34) *)
  0x026e9c83;       (* riscv_LH S9 T4 (word 38) *)
  0x02ae9d03;       (* riscv_LH S10 T4 (word 42) *)
  0x02ee9d83;       (* riscv_LH S11 T4 (word 46) *)
  0x032e9703;       (* riscv_LH A4 T4 (word 50) *)
  0x036e9783;       (* riscv_LH A5 T4 (word 54) *)
  0x03ae9803;       (* riscv_LH A6 T4 (word 58) *)
  0x03ee9883;       (* riscv_LH A7 T4 (word 62) *)
  0x0005a603;       (* riscv_LW A2 A1 (word 0) *)
  0x408486b3;       (* riscv_SUB A3 S1 S0 *)
  0x00940433;       (* riscv_ADD S0 S0 S1 *)
  0x02c684b3;       (* riscv_MUL S1 A3 A2 *)
  0x4104d493;       (* riscv_SRAI S1 S1 16 *)
  0x00848493;       (* riscv_ADDI S1 S1 (word 8) *)
  0x025494b3;       (* riscv_MULH S1 S1 T0 *)
  0x0045a603;       (* riscv_LW A2 A1 (word 4) *)
  0x412986b3;       (* riscv_SUB A3 S3 S2 *)
  0x01390933;       (* riscv_ADD S2 S2 S3 *)
  0x02c689b3;       (* riscv_MUL S3 A3 A2 *)
  0x4109d993;       (* riscv_SRAI S3 S3 16 *)
  0x00898993;       (* riscv_ADDI S3 S3 (word 8) *)
  0x025999b3;       (* riscv_MULH S3 S3 T0 *)
  0x0085a603;       (* riscv_LW A2 A1 (word 8) *)
  0x414a86b3;       (* riscv_SUB A3 S5 S4 *)
  0x015a0a33;       (* riscv_ADD S4 S4 S5 *)
  0x02c68ab3;       (* riscv_MUL S5 A3 A2 *)
  0x410ada93;       (* riscv_SRAI S5 S5 16 *)
  0x008a8a93;       (* riscv_ADDI S5 S5 (word 8) *)
  0x025a9ab3;       (* riscv_MULH S5 S5 T0 *)
  0x00c5a603;       (* riscv_LW A2 A1 (word 12) *)
  0x416b86b3;       (* riscv_SUB A3 S7 S6 *)
  0x017b0b33;       (* riscv_ADD S6 S6 S7 *)
  0x02c68bb3;       (* riscv_MUL S7 A3 A2 *)
  0x410bdb93;       (* riscv_SRAI S7 S7 16 *)
  0x008b8b93;       (* riscv_ADDI S7 S7 (word 8) *)
  0x025b9bb3;       (* riscv_MULH S7 S7 T0 *)
  0x0105a603;       (* riscv_LW A2 A1 (word 16) *)
  0x418c86b3;       (* riscv_SUB A3 S9 S8 *)
  0x019c0c33;       (* riscv_ADD S8 S8 S9 *)
  0x02c68cb3;       (* riscv_MUL S9 A3 A2 *)
  0x410cdc93;       (* riscv_SRAI S9 S9 16 *)
  0x008c8c93;       (* riscv_ADDI S9 S9 (word 8) *)
  0x025c9cb3;       (* riscv_MULH S9 S9 T0 *)
  0x0145a603;       (* riscv_LW A2 A1 (word 20) *)
  0x41ad86b3;       (* riscv_SUB A3 S11 S10 *)
  0x01bd0d33;       (* riscv_ADD S10 S10 S11 *)
  0x02c68db3;       (* riscv_MUL S11 A3 A2 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x0185a603;       (* riscv_LW A2 A1 (word 24) *)
  0x40e786b3;       (* riscv_SUB A3 A5 A4 *)
  0x00f70733;       (* riscv_ADD A4 A4 A5 *)
  0x02c687b3;       (* riscv_MUL A5 A3 A2 *)
  0x4107d793;       (* riscv_SRAI A5 A5 16 *)
  0x00878793;       (* riscv_ADDI A5 A5 (word 8) *)
  0x025797b3;       (* riscv_MULH A5 A5 T0 *)
  0x01c5a603;       (* riscv_LW A2 A1 (word 28) *)
  0x410886b3;       (* riscv_SUB A3 A7 A6 *)
  0x01180833;       (* riscv_ADD A6 A6 A7 *)
  0x02c688b3;       (* riscv_MUL A7 A3 A2 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x0205a603;       (* riscv_LW A2 A1 (word 32) *)
  0x408906b3;       (* riscv_SUB A3 S2 S0 *)
  0x01240433;       (* riscv_ADD S0 S0 S2 *)
  0x02c68933;       (* riscv_MUL S2 A3 A2 *)
  0x41095913;       (* riscv_SRAI S2 S2 16 *)
  0x00890913;       (* riscv_ADDI S2 S2 (word 8) *)
  0x02591933;       (* riscv_MULH S2 S2 T0 *)
  0x409986b3;       (* riscv_SUB A3 S3 S1 *)
  0x013484b3;       (* riscv_ADD S1 S1 S3 *)
  0x02c689b3;       (* riscv_MUL S3 A3 A2 *)
  0x4109d993;       (* riscv_SRAI S3 S3 16 *)
  0x00898993;       (* riscv_ADDI S3 S3 (word 8) *)
  0x025999b3;       (* riscv_MULH S3 S3 T0 *)
  0x0245a603;       (* riscv_LW A2 A1 (word 36) *)
  0x414b06b3;       (* riscv_SUB A3 S6 S4 *)
  0x016a0a33;       (* riscv_ADD S4 S4 S6 *)
  0x02c68b33;       (* riscv_MUL S6 A3 A2 *)
  0x410b5b13;       (* riscv_SRAI S6 S6 16 *)
  0x008b0b13;       (* riscv_ADDI S6 S6 (word 8) *)
  0x025b1b33;       (* riscv_MULH S6 S6 T0 *)
  0x415b86b3;       (* riscv_SUB A3 S7 S5 *)
  0x017a8ab3;       (* riscv_ADD S5 S5 S7 *)
  0x02c68bb3;       (* riscv_MUL S7 A3 A2 *)
  0x410bdb93;       (* riscv_SRAI S7 S7 16 *)
  0x008b8b93;       (* riscv_ADDI S7 S7 (word 8) *)
  0x025b9bb3;       (* riscv_MULH S7 S7 T0 *)
  0x0285a603;       (* riscv_LW A2 A1 (word 40) *)
  0x418d06b3;       (* riscv_SUB A3 S10 S8 *)
  0x01ac0c33;       (* riscv_ADD S8 S8 S10 *)
  0x02c68d33;       (* riscv_MUL S10 A3 A2 *)
  0x410d5d13;       (* riscv_SRAI S10 S10 16 *)
  0x008d0d13;       (* riscv_ADDI S10 S10 (word 8) *)
  0x025d1d33;       (* riscv_MULH S10 S10 T0 *)
  0x419d86b3;       (* riscv_SUB A3 S11 S9 *)
  0x01bc8cb3;       (* riscv_ADD S9 S9 S11 *)
  0x02c68db3;       (* riscv_MUL S11 A3 A2 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x02c5a603;       (* riscv_LW A2 A1 (word 44) *)
  0x40e806b3;       (* riscv_SUB A3 A6 A4 *)
  0x01070733;       (* riscv_ADD A4 A4 A6 *)
  0x02c68833;       (* riscv_MUL A6 A3 A2 *)
  0x41085813;       (* riscv_SRAI A6 A6 16 *)
  0x00880813;       (* riscv_ADDI A6 A6 (word 8) *)
  0x02581833;       (* riscv_MULH A6 A6 T0 *)
  0x40f886b3;       (* riscv_SUB A3 A7 A5 *)
  0x011787b3;       (* riscv_ADD A5 A5 A7 *)
  0x02c688b3;       (* riscv_MUL A7 A3 A2 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x0305a603;       (* riscv_LW A2 A1 (word 48) *)
  0x408a06b3;       (* riscv_SUB A3 S4 S0 *)
  0x01440433;       (* riscv_ADD S0 S0 S4 *)
  0x02c68a33;       (* riscv_MUL S4 A3 A2 *)
  0x410a5a13;       (* riscv_SRAI S4 S4 16 *)
  0x008a0a13;       (* riscv_ADDI S4 S4 (word 8) *)
  0x025a1a33;       (* riscv_MULH S4 S4 T0 *)
  0x409a86b3;       (* riscv_SUB A3 S5 S1 *)
  0x015484b3;       (* riscv_ADD S1 S1 S5 *)
  0x02c68ab3;       (* riscv_MUL S5 A3 A2 *)
  0x410ada93;       (* riscv_SRAI S5 S5 16 *)
  0x008a8a93;       (* riscv_ADDI S5 S5 (word 8) *)
  0x025a9ab3;       (* riscv_MULH S5 S5 T0 *)
  0x412b06b3;       (* riscv_SUB A3 S6 S2 *)
  0x01690933;       (* riscv_ADD S2 S2 S6 *)
  0x02c68b33;       (* riscv_MUL S6 A3 A2 *)
  0x410b5b13;       (* riscv_SRAI S6 S6 16 *)
  0x008b0b13;       (* riscv_ADDI S6 S6 (word 8) *)
  0x025b1b33;       (* riscv_MULH S6 S6 T0 *)
  0x413b86b3;       (* riscv_SUB A3 S7 S3 *)
  0x017989b3;       (* riscv_ADD S3 S3 S7 *)
  0x02c68bb3;       (* riscv_MUL S7 A3 A2 *)
  0x410bdb93;       (* riscv_SRAI S7 S7 16 *)
  0x008b8b93;       (* riscv_ADDI S7 S7 (word 8) *)
  0x025b9bb3;       (* riscv_MULH S7 S7 T0 *)
  0x0345a603;       (* riscv_LW A2 A1 (word 52) *)
  0x418706b3;       (* riscv_SUB A3 A4 S8 *)
  0x00ec0c33;       (* riscv_ADD S8 S8 A4 *)
  0x02c68733;       (* riscv_MUL A4 A3 A2 *)
  0x41075713;       (* riscv_SRAI A4 A4 16 *)
  0x00870713;       (* riscv_ADDI A4 A4 (word 8) *)
  0x02571733;       (* riscv_MULH A4 A4 T0 *)
  0x419786b3;       (* riscv_SUB A3 A5 S9 *)
  0x00fc8cb3;       (* riscv_ADD S9 S9 A5 *)
  0x02c687b3;       (* riscv_MUL A5 A3 A2 *)
  0x4107d793;       (* riscv_SRAI A5 A5 16 *)
  0x00878793;       (* riscv_ADDI A5 A5 (word 8) *)
  0x025797b3;       (* riscv_MULH A5 A5 T0 *)
  0x41a806b3;       (* riscv_SUB A3 A6 S10 *)
  0x010d0d33;       (* riscv_ADD S10 S10 A6 *)
  0x02c68833;       (* riscv_MUL A6 A3 A2 *)
  0x41085813;       (* riscv_SRAI A6 A6 16 *)
  0x00880813;       (* riscv_ADDI A6 A6 (word 8) *)
  0x02581833;       (* riscv_MULH A6 A6 T0 *)
  0x41b886b3;       (* riscv_SUB A3 A7 S11 *)
  0x011d8db3;       (* riscv_ADD S11 S11 A7 *)
  0x02c688b3;       (* riscv_MUL A7 A3 A2 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x0385a603;       (* riscv_LW A2 A1 (word 56) *)
  0x408c06b3;       (* riscv_SUB A3 S8 S0 *)
  0x01840433;       (* riscv_ADD S0 S0 S8 *)
  0x02c68c33;       (* riscv_MUL S8 A3 A2 *)
  0x410c5c13;       (* riscv_SRAI S8 S8 16 *)
  0x008c0c13;       (* riscv_ADDI S8 S8 (word 8) *)
  0x025c1c33;       (* riscv_MULH S8 S8 T0 *)
  0x409c86b3;       (* riscv_SUB A3 S9 S1 *)
  0x019484b3;       (* riscv_ADD S1 S1 S9 *)
  0x02c68cb3;       (* riscv_MUL S9 A3 A2 *)
  0x410cdc93;       (* riscv_SRAI S9 S9 16 *)
  0x008c8c93;       (* riscv_ADDI S9 S9 (word 8) *)
  0x025c9cb3;       (* riscv_MULH S9 S9 T0 *)
  0x412d06b3;       (* riscv_SUB A3 S10 S2 *)
  0x01a90933;       (* riscv_ADD S2 S2 S10 *)
  0x02c68d33;       (* riscv_MUL S10 A3 A2 *)
  0x410d5d13;       (* riscv_SRAI S10 S10 16 *)
  0x008d0d13;       (* riscv_ADDI S10 S10 (word 8) *)
  0x025d1d33;       (* riscv_MULH S10 S10 T0 *)
  0x413d86b3;       (* riscv_SUB A3 S11 S3 *)
  0x01b989b3;       (* riscv_ADD S3 S3 S11 *)
  0x02c68db3;       (* riscv_MUL S11 A3 A2 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x414706b3;       (* riscv_SUB A3 A4 S4 *)
  0x00ea0a33;       (* riscv_ADD S4 S4 A4 *)
  0x02c68733;       (* riscv_MUL A4 A3 A2 *)
  0x41075713;       (* riscv_SRAI A4 A4 16 *)
  0x00870713;       (* riscv_ADDI A4 A4 (word 8) *)
  0x02571733;       (* riscv_MULH A4 A4 T0 *)
  0x415786b3;       (* riscv_SUB A3 A5 S5 *)
  0x00fa8ab3;       (* riscv_ADD S5 S5 A5 *)
  0x02c687b3;       (* riscv_MUL A5 A3 A2 *)
  0x4107d793;       (* riscv_SRAI A5 A5 16 *)
  0x00878793;       (* riscv_ADDI A5 A5 (word 8) *)
  0x025797b3;       (* riscv_MULH A5 A5 T0 *)
  0x416806b3;       (* riscv_SUB A3 A6 S6 *)
  0x010b0b33;       (* riscv_ADD S6 S6 A6 *)
  0x02c68833;       (* riscv_MUL A6 A3 A2 *)
  0x41085813;       (* riscv_SRAI A6 A6 16 *)
  0x00880813;       (* riscv_ADDI A6 A6 (word 8) *)
  0x02581833;       (* riscv_MULH A6 A6 T0 *)
  0x417886b3;       (* riscv_SUB A3 A7 S7 *)
  0x011b8bb3;       (* riscv_ADD S7 S7 A7 *)
  0x02c688b3;       (* riscv_MUL A7 A3 A2 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x02740433;       (* riscv_MUL S0 S0 T2 *)
  0x41045413;       (* riscv_SRAI S0 S0 16 *)
  0x00840413;       (* riscv_ADDI S0 S0 (word 8) *)
  0x02541433;       (* riscv_MULH S0 S0 T0 *)
  0x008e9123;       (* riscv_SH S0 T4 (word 2) *)
  0x009e9323;       (* riscv_SH S1 T4 (word 6) *)
  0x012e9523;       (* riscv_SH S2 T4 (word 10) *)
  0x013e9723;       (* riscv_SH S3 T4 (word 14) *)
  0x014e9923;       (* riscv_SH S4 T4 (word 18) *)
  0x015e9b23;       (* riscv_SH S5 T4 (word 22) *)
  0x016e9d23;       (* riscv_SH S6 T4 (word 26) *)
  0x017e9f23;       (* riscv_SH S7 T4 (word 30) *)
  0x038e9123;       (* riscv_SH S8 T4 (word 34) *)
  0x039e9323;       (* riscv_SH S9 T4 (word 38) *)
  0x03ae9523;       (* riscv_SH S10 T4 (word 42) *)
  0x03be9723;       (* riscv_SH S11 T4 (word 46) *)
  0x02ee9923;       (* riscv_SH A4 T4 (word 50) *)
  0x02fe9b23;       (* riscv_SH A5 T4 (word 54) *)
  0x030e9d23;       (* riscv_SH A6 T4 (word 58) *)
  0x031e9f23;       (* riscv_SH A7 T4 (word 62) *)
  0x03c58593;       (* riscv_ADDI A1 A1 (word 60) *)
  0x040e8e93;       (* riscv_ADDI T4 T4 (word 64) *)
  0x87ce90e3;       (* riscv_BNE T4 T3 (word 4294965344) *)
  0x0005a403;       (* riscv_LW S0 A1 (word 0) *)
  0x0045a483;       (* riscv_LW S1 A1 (word 4) *)
  0x0085a903;       (* riscv_LW S2 A1 (word 8) *)
  0x00c5a983;       (* riscv_LW S3 A1 (word 12) *)
  0x0105aa03;       (* riscv_LW S4 A1 (word 16) *)
  0x0145aa83;       (* riscv_LW S5 A1 (word 20) *)
  0x0185ab03;       (* riscv_LW S6 A1 (word 24) *)
  0x275f7bb7;       (* riscv_LUI S7 (word 660566016) *)
  0xed0b8b93;       (* riscv_ADDI S7 S7 (word 4294966992) *)
  0x00050e93;       (* riscv_ADDI T4 A0 (word 0) *)
  0x04050e13;       (* riscv_ADDI T3 A0 (word 64) *)
  0x000e9703;       (* riscv_LH A4 T4 (word 0) *)
  0x040e9783;       (* riscv_LH A5 T4 (word 64) *)
  0x080e9803;       (* riscv_LH A6 T4 (word 128) *)
  0x0c0e9883;       (* riscv_LH A7 T4 (word 192) *)
  0x100e9c03;       (* riscv_LH S8 T4 (word 256) *)
  0x140e9c83;       (* riscv_LH S9 T4 (word 320) *)
  0x180e9d03;       (* riscv_LH S10 T4 (word 384) *)
  0x1c0e9d83;       (* riscv_LH S11 T4 (word 448) *)
  0x40e786b3;       (* riscv_SUB A3 A5 A4 *)
  0x00f70733;       (* riscv_ADD A4 A4 A5 *)
  0x028687b3;       (* riscv_MUL A5 A3 S0 *)
  0x4107d793;       (* riscv_SRAI A5 A5 16 *)
  0x00878793;       (* riscv_ADDI A5 A5 (word 8) *)
  0x025797b3;       (* riscv_MULH A5 A5 T0 *)
  0x410886b3;       (* riscv_SUB A3 A7 A6 *)
  0x01180833;       (* riscv_ADD A6 A6 A7 *)
  0x029688b3;       (* riscv_MUL A7 A3 S1 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x418c86b3;       (* riscv_SUB A3 S9 S8 *)
  0x019c0c33;       (* riscv_ADD S8 S8 S9 *)
  0x03268cb3;       (* riscv_MUL S9 A3 S2 *)
  0x410cdc93;       (* riscv_SRAI S9 S9 16 *)
  0x008c8c93;       (* riscv_ADDI S9 S9 (word 8) *)
  0x025c9cb3;       (* riscv_MULH S9 S9 T0 *)
  0x41ad86b3;       (* riscv_SUB A3 S11 S10 *)
  0x01bd0d33;       (* riscv_ADD S10 S10 S11 *)
  0x03368db3;       (* riscv_MUL S11 A3 S3 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x40e806b3;       (* riscv_SUB A3 A6 A4 *)
  0x01070733;       (* riscv_ADD A4 A4 A6 *)
  0x03468833;       (* riscv_MUL A6 A3 S4 *)
  0x41085813;       (* riscv_SRAI A6 A6 16 *)
  0x00880813;       (* riscv_ADDI A6 A6 (word 8) *)
  0x02581833;       (* riscv_MULH A6 A6 T0 *)
  0x40f886b3;       (* riscv_SUB A3 A7 A5 *)
  0x011787b3;       (* riscv_ADD A5 A5 A7 *)
  0x034688b3;       (* riscv_MUL A7 A3 S4 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x418d06b3;       (* riscv_SUB A3 S10 S8 *)
  0x01ac0c33;       (* riscv_ADD S8 S8 S10 *)
  0x03568d33;       (* riscv_MUL S10 A3 S5 *)
  0x410d5d13;       (* riscv_SRAI S10 S10 16 *)
  0x008d0d13;       (* riscv_ADDI S10 S10 (word 8) *)
  0x025d1d33;       (* riscv_MULH S10 S10 T0 *)
  0x419d86b3;       (* riscv_SUB A3 S11 S9 *)
  0x01bc8cb3;       (* riscv_ADD S9 S9 S11 *)
  0x03568db3;       (* riscv_MUL S11 A3 S5 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x40ec06b3;       (* riscv_SUB A3 S8 A4 *)
  0x01870733;       (* riscv_ADD A4 A4 S8 *)
  0x03668c33;       (* riscv_MUL S8 A3 S6 *)
  0x410c5c13;       (* riscv_SRAI S8 S8 16 *)
  0x008c0c13;       (* riscv_ADDI S8 S8 (word 8) *)
  0x025c1c33;       (* riscv_MULH S8 S8 T0 *)
  0x40fc86b3;       (* riscv_SUB A3 S9 A5 *)
  0x019787b3;       (* riscv_ADD A5 A5 S9 *)
  0x03668cb3;       (* riscv_MUL S9 A3 S6 *)
  0x410cdc93;       (* riscv_SRAI S9 S9 16 *)
  0x008c8c93;       (* riscv_ADDI S9 S9 (word 8) *)
  0x025c9cb3;       (* riscv_MULH S9 S9 T0 *)
  0x410d06b3;       (* riscv_SUB A3 S10 A6 *)
  0x01a80833;       (* riscv_ADD A6 A6 S10 *)
  0x03668d33;       (* riscv_MUL S10 A3 S6 *)
  0x410d5d13;       (* riscv_SRAI S10 S10 16 *)
  0x008d0d13;       (* riscv_ADDI S10 S10 (word 8) *)
  0x025d1d33;       (* riscv_MULH S10 S10 T0 *)
  0x411d86b3;       (* riscv_SUB A3 S11 A7 *)
  0x01b888b3;       (* riscv_ADD A7 A7 S11 *)
  0x03668db3;       (* riscv_MUL S11 A3 S6 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x03770733;       (* riscv_MUL A4 A4 S7 *)
  0x41075713;       (* riscv_SRAI A4 A4 16 *)
  0x00870713;       (* riscv_ADDI A4 A4 (word 8) *)
  0x02571733;       (* riscv_MULH A4 A4 T0 *)
  0x037787b3;       (* riscv_MUL A5 A5 S7 *)
  0x4107d793;       (* riscv_SRAI A5 A5 16 *)
  0x00878793;       (* riscv_ADDI A5 A5 (word 8) *)
  0x025797b3;       (* riscv_MULH A5 A5 T0 *)
  0x03780833;       (* riscv_MUL A6 A6 S7 *)
  0x41085813;       (* riscv_SRAI A6 A6 16 *)
  0x00880813;       (* riscv_ADDI A6 A6 (word 8) *)
  0x02581833;       (* riscv_MULH A6 A6 T0 *)
  0x037888b3;       (* riscv_MUL A7 A7 S7 *)
  0x4108d893;       (* riscv_SRAI A7 A7 16 *)
  0x00888893;       (* riscv_ADDI A7 A7 (word 8) *)
  0x025898b3;       (* riscv_MULH A7 A7 T0 *)
  0x037c0c33;       (* riscv_MUL S8 S8 S7 *)
  0x410c5c13;       (* riscv_SRAI S8 S8 16 *)
  0x008c0c13;       (* riscv_ADDI S8 S8 (word 8) *)
  0x025c1c33;       (* riscv_MULH S8 S8 T0 *)
  0x037c8cb3;       (* riscv_MUL S9 S9 S7 *)
  0x410cdc93;       (* riscv_SRAI S9 S9 16 *)
  0x008c8c93;       (* riscv_ADDI S9 S9 (word 8) *)
  0x025c9cb3;       (* riscv_MULH S9 S9 T0 *)
  0x037d0d33;       (* riscv_MUL S10 S10 S7 *)
  0x410d5d13;       (* riscv_SRAI S10 S10 16 *)
  0x008d0d13;       (* riscv_ADDI S10 S10 (word 8) *)
  0x025d1d33;       (* riscv_MULH S10 S10 T0 *)
  0x037d8db3;       (* riscv_MUL S11 S11 S7 *)
  0x410ddd93;       (* riscv_SRAI S11 S11 16 *)
  0x008d8d93;       (* riscv_ADDI S11 S11 (word 8) *)
  0x025d9db3;       (* riscv_MULH S11 S11 T0 *)
  0x00ee9023;       (* riscv_SH A4 T4 (word 0) *)
  0x04fe9023;       (* riscv_SH A5 T4 (word 64) *)
  0x090e9023;       (* riscv_SH A6 T4 (word 128) *)
  0x0d1e9023;       (* riscv_SH A7 T4 (word 192) *)
  0x118e9023;       (* riscv_SH S8 T4 (word 256) *)
  0x159e9023;       (* riscv_SH S9 T4 (word 320) *)
  0x19ae9023;       (* riscv_SH S10 T4 (word 384) *)
  0x1dbe9023;       (* riscv_SH S11 T4 (word 448) *)
  0x002e8e93;       (* riscv_ADDI T4 T4 (word 2) *)
  0xe1ce9ee3;       (* riscv_BNE T4 T3 (word 4294966812) *)
  0x00012403;       (* riscv_LW S0 SP (word 0) *)
  0x00412483;       (* riscv_LW S1 SP (word 4) *)
  0x00812903;       (* riscv_LW S2 SP (word 8) *)
  0x00c12983;       (* riscv_LW S3 SP (word 12) *)
  0x01012a03;       (* riscv_LW S4 SP (word 16) *)
  0x01412a83;       (* riscv_LW S5 SP (word 20) *)
  0x01812b03;       (* riscv_LW S6 SP (word 24) *)
  0x01c12b83;       (* riscv_LW S7 SP (word 28) *)
  0x02012c03;       (* riscv_LW S8 SP (word 32) *)
  0x02412c83;       (* riscv_LW S9 SP (word 36) *)
  0x02812d03;       (* riscv_LW S10 SP (word 40) *)
  0x02c12d83;       (* riscv_LW S11 SP (word 44) *)
  0x03010113;       (* riscv_ADDI SP SP (word 48) *)
  0x00008067       (* riscv_JALR ZERO RA (word 0) *)
];;
(*** BYTECODE END ***)

let MLKEM_INTT_EXEC = RISCV_MK_EXEC_RULE mlkem_intt_mc;;

needs "mlkem_native/riscv32/proofs/mlkem_intt_loops.ml";;

(* Proof outline:

   1. The checked bytecode above fixes the exact instructions being proved.
   2. `mlkem_intt_loops.ml` states and proves the loop theorems from the
      description `MLKEM_INTT_PROFILE` of this routine: the first loop
      (layers 7-4) and the second loop (layers 3-1 and the scaling). Each
      loop body is simulated once for a symbolic iteration.
   3. `RV32_MLKEM_INTT_LAYOUT_CORRECT` proves that the coefficients the two
      loops leave in memory are congruent to `inverse_ntt` and bounded.
   4. The subroutine theorems add the register save and restore and the
      return. *)

let MLKEM_INTT_PROFILE =
  { mc = "mlkem_intt_mc"; exec = MLKEM_INTT_EXEC;
    p1_head = 72; g_steps = 243; p2_steps = 121 };;

let MLKEM_INTT_SETUP = prove
 (rv32_intt_setup_goal MLKEM_INTT_PROFILE, rv32_intt_setup_tac MLKEM_INTT_PROFILE);;

let MLKEM_INTT_PASS1_GROUP0 = prove
 (rv32_intt_pass1_groupw_goal MLKEM_INTT_PROFILE 0,
  rv32_intt_pass1_groupw_tac
   (prove(rv32_intt_pass1_group_goal MLKEM_INTT_PROFILE 0,
          rv32_intt_pass1_group_tac MLKEM_INTT_PROFILE 0)));;

let MLKEM_INTT_PASS1_GROUP1 = prove
 (rv32_intt_pass1_groupw_goal MLKEM_INTT_PROFILE 1,
  rv32_intt_pass1_groupw_tac
   (prove(rv32_intt_pass1_group_goal MLKEM_INTT_PROFILE 1,
          rv32_intt_pass1_group_tac MLKEM_INTT_PROFILE 1)));;

let MLKEM_INTT_PASS1_TAIL = prove
 (rv32_intt_pass1_tail_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass1_tail_tac MLKEM_INTT_PROFILE);;

let MLKEM_INTT_PASS1_BODY = prove
 (rv32_intt_pass1_body_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass1_body_tac MLKEM_INTT_PROFILE
    MLKEM_INTT_PASS1_GROUP0 MLKEM_INTT_PASS1_GROUP1 MLKEM_INTT_PASS1_TAIL);;

let MLKEM_INTT_PASS1_BACKEDGE = prove
 (rv32_intt_pass1_backedge_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass1_backedge_tac MLKEM_INTT_PROFILE);;

let MLKEM_INTT_PASS1_EXIT = prove
 (rv32_intt_pass1_exit_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass1_exit_tac MLKEM_INTT_PROFILE);;

let MLKEM_INTT_PASS1_LOOP = prove
 (rv32_intt_pass1_loop_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass1_loop_tac MLKEM_INTT_PROFILE
    MLKEM_INTT_PASS1_BODY MLKEM_INTT_PASS1_BACKEDGE MLKEM_INTT_PASS1_EXIT);;

let MLKEM_INTT_PASS2_BODY = prove
 (rv32_intt_pass2_body_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass2_body_tac MLKEM_INTT_PROFILE);;

let MLKEM_INTT_PASS2_BACKEDGE = prove
 (rv32_intt_pass2_backedge_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass2_backedge_tac MLKEM_INTT_PROFILE);;

let MLKEM_INTT_PASS2_EXIT = prove
 (rv32_intt_pass2_exit_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass2_exit_tac MLKEM_INTT_PROFILE);;

let MLKEM_INTT_PASS2_LOOP = prove
 (rv32_intt_pass2_loop_goal MLKEM_INTT_PROFILE,
  rv32_intt_pass2_loop_tac MLKEM_INTT_PROFILE
    MLKEM_INTT_PASS2_BODY MLKEM_INTT_PASS2_BACKEDGE MLKEM_INTT_PASS2_EXIT);;

let MLKEM_INTT_CORE_CORRECT = prove
 (`!a z:int32. !x:num->int16. !pc:num.
    aligned 2 a /\ aligned 4 z /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_intt_mc) (a,512) /\
    nonoverlapping (a,512) (z,508)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_intt_mc /\
           read PC s = word (pc + 52) /\
           C_ARGUMENTS [a; z] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add a (word(2 * i)))) s = x i) /\
           (!i. i < 127 ==>
             read(memory :> bytes32(word_add z (word(4 * i)))) s =
             iword(EL i rv32_mlkem_intt_zetas)))
      (\s. read PC s = word (pc + 2560) /\
           !i. i < 256 ==>
             let zi = read(memory :> bytes16(word_add a (word(2 * i)))) s in
             (ival zi == inverse_ntt (ival o x) i) (mod &3329) /\
             abs(ival zi) <= &1664)
      (MAYCHANGE [PC; T0; T1; T2; T3; T4; T5; T6; A0; A1; A2; A3; A4; A5; A6; A7;
                  S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11] ,,
       MAYCHANGE [memory :> bytes(a,512)] ,,
       MAYCHANGE [events])`,
  rv32_intt_core_tac MLKEM_INTT_PROFILE
    MLKEM_INTT_SETUP MLKEM_INTT_PASS1_LOOP MLKEM_INTT_PASS2_LOOP);;

(* NOTE: This must be kept in sync with the CBMC specification
 * in mlkem/src/native/rv32im/src/arith_native_rv32im.h *)

let MLKEM_INTT_SUBROUTINE_CORRECT = prove
 (`!a z:int32. !x:num->int16. !pc:num.
    !stackpointer returnaddress:int32.
    aligned 2 a /\ aligned 4 z /\
    aligned 16 stackpointer /\
    aligned 4 returnaddress /\
    ALLPAIRS nonoverlapping
      [(a,512); (word_sub stackpointer (word 48),48)]
      [((word pc):int32,LENGTH mlkem_intt_mc); (z,508)] /\
    nonoverlapping (a,512) (word_sub stackpointer (word 48),48)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_intt_mc /\
           read PC s = word pc /\
           read SP s = stackpointer /\
           read RA s = returnaddress /\
           C_ARGUMENTS [a; z] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add a (word(2 * i)))) s = x i) /\
           (!i. i < 127 ==>
             read(memory :> bytes32(word_add z (word(4 * i)))) s =
             iword(EL i rv32_mlkem_intt_zetas)))
      (\s. read PC s = returnaddress /\
           read SP s = stackpointer /\
           !i. i < 256 ==>
             let zi = read(memory :> bytes16(word_add a (word(2 * i)))) s in
             (ival zi == inverse_ntt (ival o x) i) (mod &3329) /\
             abs(ival zi) <= &1664)
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE
        [memory :> bytes(a,512);
         memory :> bytes(word_sub stackpointer (word 48),48)])`,
  REWRITE_TAC[fst MLKEM_INTT_EXEC] THEN
  RISCV_ADD_RETURN_STACK_TAC MLKEM_INTT_EXEC
    (REWRITE_RULE[fst MLKEM_INTT_EXEC] MLKEM_INTT_CORE_CORRECT)
    `[S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11]` 48);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory-safety proof.                                    *)
(*                                                                           *)
(* We assume that RV32 MUL and MULH have operand-independent latency. The    *)
(* model therefore emits no microarchitectural timing event for them.        *)
(* ------------------------------------------------------------------------- *)

needs "s2n_bignum/riscv/proofs/consttime.ml";;
needs "mlkem_native/riscv32/proofs/consttime_aux.ml";;

let mlkem_intt_rv32im_signature =
  ([("a","int16_t[static 256]","false");
    ("z","int32_t[static 127]","true")],
   "void",
   [("a","256",2); ("z","127",4)],
   [("a","256",2)],
   []);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    mlkem_intt_rv32im_signature
    MLKEM_INTT_SUBROUTINE_CORRECT
    MLKEM_INTT_EXEC;;

let MLKEM_INTT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e a z pc stackpointer returnaddress.
       aligned 2 a /\
       aligned 4 z /\
       aligned 16 stackpointer /\
       aligned 4 returnaddress /\
       ALLPAIRS nonoverlapping
         [a,512; word_sub stackpointer (word 48),48]
         [word pc,LENGTH mlkem_intt_mc; z,508] /\
       nonoverlapping (a,512) (word_sub stackpointer (word 48),48)
       ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_intt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read RA s = returnaddress /\
                C_ARGUMENTS [a; z] s /\
                read events s = e)
           (\s. read PC s = returnaddress /\
                exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events z a pc
                         (word_sub stackpointer (word 48)) returnaddress /\
                  memaccess_inbounds e2
                    [a,512; z,508; word_sub stackpointer (word 48),48]
                    [a,512; word_sub stackpointer (word 48),48])
           (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars MLKEM_INTT_EXEC);;
