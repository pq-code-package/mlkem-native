(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Forward number-theoretic transform.                                       *)
(* ========================================================================= *)

(* This file proves that the RV32 routine computes the forward NTT of the polynomial `a` in place, with
   the output congruent to the C reference and bounded by 14984 for
   inputs bounded by q - 1.
   `MLKEM_NTT_CORE_CORRECT` proves the result for the code between the register
   save and restore.
   `MLKEM_NTT_SUBROUTINE_CORRECT` proves the same result for a normal call to the
   complete function: it starts at the function entry, returns to the
   caller, restores the stack pointer, and preserves the required registers.
   `MLKEM_NTT_SUBROUTINE_SAFE` proves that the function accesses only the
   permitted memory and that its instruction and memory-access trace does
   not depend on the coefficients.

   The trace theorem assumes that RV32 `MUL` and `MULH` have
   operand-independent latency. The model therefore emits no
   microarchitectural timing event for either instruction. *)

needs "s2n_bignum/riscv/proofs/base.ml";;

(**** print_literal_from_elf "riscv32/mlkem/mlkem_ntt_rv32im_asm.o";;
 ****)

let mlkem_ntt_mc = define_assert_from_elf
  "mlkem_ntt_mc"
  "riscv32/mlkem/mlkem_ntt_rv32im_asm.o"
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
  0x0005a403;       (* riscv_LW S0 A1 (word 0) *)
  0x0045a483;       (* riscv_LW S1 A1 (word 4) *)
  0x0085a903;       (* riscv_LW S2 A1 (word 8) *)
  0x00c5a983;       (* riscv_LW S3 A1 (word 12) *)
  0x0105aa03;       (* riscv_LW S4 A1 (word 16) *)
  0x0145aa83;       (* riscv_LW S5 A1 (word 20) *)
  0x0185ab03;       (* riscv_LW S6 A1 (word 24) *)
  0x01c58593;       (* riscv_ADDI A1 A1 (word 28) *)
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
  0x028c06b3;       (* riscv_MUL A3 S8 S0 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d70c33;       (* riscv_SUB S8 A4 A3 *)
  0x00d70733;       (* riscv_ADD A4 A4 A3 *)
  0x028c86b3;       (* riscv_MUL A3 S9 S0 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d78cb3;       (* riscv_SUB S9 A5 A3 *)
  0x00d787b3;       (* riscv_ADD A5 A5 A3 *)
  0x028d06b3;       (* riscv_MUL A3 S10 S0 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d80d33;       (* riscv_SUB S10 A6 A3 *)
  0x00d80833;       (* riscv_ADD A6 A6 A3 *)
  0x028d86b3;       (* riscv_MUL A3 S11 S0 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d88db3;       (* riscv_SUB S11 A7 A3 *)
  0x00d888b3;       (* riscv_ADD A7 A7 A3 *)
  0x029806b3;       (* riscv_MUL A3 A6 S1 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d70833;       (* riscv_SUB A6 A4 A3 *)
  0x00d70733;       (* riscv_ADD A4 A4 A3 *)
  0x029886b3;       (* riscv_MUL A3 A7 S1 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d788b3;       (* riscv_SUB A7 A5 A3 *)
  0x00d787b3;       (* riscv_ADD A5 A5 A3 *)
  0x032d06b3;       (* riscv_MUL A3 S10 S2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc0d33;       (* riscv_SUB S10 S8 A3 *)
  0x00dc0c33;       (* riscv_ADD S8 S8 A3 *)
  0x032d86b3;       (* riscv_MUL A3 S11 S2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc8db3;       (* riscv_SUB S11 S9 A3 *)
  0x00dc8cb3;       (* riscv_ADD S9 S9 A3 *)
  0x033786b3;       (* riscv_MUL A3 A5 S3 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d707b3;       (* riscv_SUB A5 A4 A3 *)
  0x00d70733;       (* riscv_ADD A4 A4 A3 *)
  0x034886b3;       (* riscv_MUL A3 A7 S4 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d808b3;       (* riscv_SUB A7 A6 A3 *)
  0x00d80833;       (* riscv_ADD A6 A6 A3 *)
  0x035c86b3;       (* riscv_MUL A3 S9 S5 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc0cb3;       (* riscv_SUB S9 S8 A3 *)
  0x00dc0c33;       (* riscv_ADD S8 S8 A3 *)
  0x036d86b3;       (* riscv_MUL A3 S11 S6 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dd0db3;       (* riscv_SUB S11 S10 A3 *)
  0x00dd0d33;       (* riscv_ADD S10 S10 A3 *)
  0x00ee9023;       (* riscv_SH A4 T4 (word 0) *)
  0x04fe9023;       (* riscv_SH A5 T4 (word 64) *)
  0x090e9023;       (* riscv_SH A6 T4 (word 128) *)
  0x0d1e9023;       (* riscv_SH A7 T4 (word 192) *)
  0x118e9023;       (* riscv_SH S8 T4 (word 256) *)
  0x159e9023;       (* riscv_SH S9 T4 (word 320) *)
  0x19ae9023;       (* riscv_SH S10 T4 (word 384) *)
  0x1dbe9023;       (* riscv_SH S11 T4 (word 448) *)
  0x002e8e93;       (* riscv_ADDI T4 T4 (word 2) *)
  0xe9ce9ee3;       (* riscv_BNE T4 T3 (word 4294966940) *)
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
  0x02cc06b3;       (* riscv_MUL A3 S8 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d40c33;       (* riscv_SUB S8 S0 A3 *)
  0x00d40433;       (* riscv_ADD S0 S0 A3 *)
  0x02cc86b3;       (* riscv_MUL A3 S9 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d48cb3;       (* riscv_SUB S9 S1 A3 *)
  0x00d484b3;       (* riscv_ADD S1 S1 A3 *)
  0x02cd06b3;       (* riscv_MUL A3 S10 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d90d33;       (* riscv_SUB S10 S2 A3 *)
  0x00d90933;       (* riscv_ADD S2 S2 A3 *)
  0x02cd86b3;       (* riscv_MUL A3 S11 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d98db3;       (* riscv_SUB S11 S3 A3 *)
  0x00d989b3;       (* riscv_ADD S3 S3 A3 *)
  0x02c706b3;       (* riscv_MUL A3 A4 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da0733;       (* riscv_SUB A4 S4 A3 *)
  0x00da0a33;       (* riscv_ADD S4 S4 A3 *)
  0x02c786b3;       (* riscv_MUL A3 A5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da87b3;       (* riscv_SUB A5 S5 A3 *)
  0x00da8ab3;       (* riscv_ADD S5 S5 A3 *)
  0x02c806b3;       (* riscv_MUL A3 A6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40db0833;       (* riscv_SUB A6 S6 A3 *)
  0x00db0b33;       (* riscv_ADD S6 S6 A3 *)
  0x02c886b3;       (* riscv_MUL A3 A7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40db88b3;       (* riscv_SUB A7 S7 A3 *)
  0x00db8bb3;       (* riscv_ADD S7 S7 A3 *)
  0x0045a603;       (* riscv_LW A2 A1 (word 4) *)
  0x02ca06b3;       (* riscv_MUL A3 S4 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d40a33;       (* riscv_SUB S4 S0 A3 *)
  0x00d40433;       (* riscv_ADD S0 S0 A3 *)
  0x02ca86b3;       (* riscv_MUL A3 S5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d48ab3;       (* riscv_SUB S5 S1 A3 *)
  0x00d484b3;       (* riscv_ADD S1 S1 A3 *)
  0x02cb06b3;       (* riscv_MUL A3 S6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d90b33;       (* riscv_SUB S6 S2 A3 *)
  0x00d90933;       (* riscv_ADD S2 S2 A3 *)
  0x02cb86b3;       (* riscv_MUL A3 S7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d98bb3;       (* riscv_SUB S7 S3 A3 *)
  0x00d989b3;       (* riscv_ADD S3 S3 A3 *)
  0x0085a603;       (* riscv_LW A2 A1 (word 8) *)
  0x02c706b3;       (* riscv_MUL A3 A4 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc0733;       (* riscv_SUB A4 S8 A3 *)
  0x00dc0c33;       (* riscv_ADD S8 S8 A3 *)
  0x02c786b3;       (* riscv_MUL A3 A5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc87b3;       (* riscv_SUB A5 S9 A3 *)
  0x00dc8cb3;       (* riscv_ADD S9 S9 A3 *)
  0x02c806b3;       (* riscv_MUL A3 A6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dd0833;       (* riscv_SUB A6 S10 A3 *)
  0x00dd0d33;       (* riscv_ADD S10 S10 A3 *)
  0x02c886b3;       (* riscv_MUL A3 A7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dd88b3;       (* riscv_SUB A7 S11 A3 *)
  0x00dd8db3;       (* riscv_ADD S11 S11 A3 *)
  0x00c5a603;       (* riscv_LW A2 A1 (word 12) *)
  0x02c906b3;       (* riscv_MUL A3 S2 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d40933;       (* riscv_SUB S2 S0 A3 *)
  0x00d40433;       (* riscv_ADD S0 S0 A3 *)
  0x02c986b3;       (* riscv_MUL A3 S3 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d489b3;       (* riscv_SUB S3 S1 A3 *)
  0x00d484b3;       (* riscv_ADD S1 S1 A3 *)
  0x0105a603;       (* riscv_LW A2 A1 (word 16) *)
  0x02cb06b3;       (* riscv_MUL A3 S6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da0b33;       (* riscv_SUB S6 S4 A3 *)
  0x00da0a33;       (* riscv_ADD S4 S4 A3 *)
  0x02cb86b3;       (* riscv_MUL A3 S7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da8bb3;       (* riscv_SUB S7 S5 A3 *)
  0x00da8ab3;       (* riscv_ADD S5 S5 A3 *)
  0x0145a603;       (* riscv_LW A2 A1 (word 20) *)
  0x02cd06b3;       (* riscv_MUL A3 S10 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc0d33;       (* riscv_SUB S10 S8 A3 *)
  0x00dc0c33;       (* riscv_ADD S8 S8 A3 *)
  0x02cd86b3;       (* riscv_MUL A3 S11 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc8db3;       (* riscv_SUB S11 S9 A3 *)
  0x00dc8cb3;       (* riscv_ADD S9 S9 A3 *)
  0x0185a603;       (* riscv_LW A2 A1 (word 24) *)
  0x02c806b3;       (* riscv_MUL A3 A6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d70833;       (* riscv_SUB A6 A4 A3 *)
  0x00d70733;       (* riscv_ADD A4 A4 A3 *)
  0x02c886b3;       (* riscv_MUL A3 A7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d788b3;       (* riscv_SUB A7 A5 A3 *)
  0x00d787b3;       (* riscv_ADD A5 A5 A3 *)
  0x01c5a603;       (* riscv_LW A2 A1 (word 28) *)
  0x02c486b3;       (* riscv_MUL A3 S1 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d404b3;       (* riscv_SUB S1 S0 A3 *)
  0x00d40433;       (* riscv_ADD S0 S0 A3 *)
  0x0205a603;       (* riscv_LW A2 A1 (word 32) *)
  0x02c986b3;       (* riscv_MUL A3 S3 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d909b3;       (* riscv_SUB S3 S2 A3 *)
  0x00d90933;       (* riscv_ADD S2 S2 A3 *)
  0x0245a603;       (* riscv_LW A2 A1 (word 36) *)
  0x02ca86b3;       (* riscv_MUL A3 S5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da0ab3;       (* riscv_SUB S5 S4 A3 *)
  0x00da0a33;       (* riscv_ADD S4 S4 A3 *)
  0x0285a603;       (* riscv_LW A2 A1 (word 40) *)
  0x02cb86b3;       (* riscv_MUL A3 S7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40db0bb3;       (* riscv_SUB S7 S6 A3 *)
  0x00db0b33;       (* riscv_ADD S6 S6 A3 *)
  0x02c5a603;       (* riscv_LW A2 A1 (word 44) *)
  0x02cc86b3;       (* riscv_MUL A3 S9 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc0cb3;       (* riscv_SUB S9 S8 A3 *)
  0x00dc0c33;       (* riscv_ADD S8 S8 A3 *)
  0x0305a603;       (* riscv_LW A2 A1 (word 48) *)
  0x02cd86b3;       (* riscv_MUL A3 S11 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dd0db3;       (* riscv_SUB S11 S10 A3 *)
  0x00dd0d33;       (* riscv_ADD S10 S10 A3 *)
  0x0345a603;       (* riscv_LW A2 A1 (word 52) *)
  0x02c786b3;       (* riscv_MUL A3 A5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d707b3;       (* riscv_SUB A5 A4 A3 *)
  0x00d70733;       (* riscv_ADD A4 A4 A3 *)
  0x0385a603;       (* riscv_LW A2 A1 (word 56) *)
  0x02c886b3;       (* riscv_MUL A3 A7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d808b3;       (* riscv_SUB A7 A6 A3 *)
  0x00d80833;       (* riscv_ADD A6 A6 A3 *)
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
  0x02cc06b3;       (* riscv_MUL A3 S8 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d40c33;       (* riscv_SUB S8 S0 A3 *)
  0x00d40433;       (* riscv_ADD S0 S0 A3 *)
  0x02cc86b3;       (* riscv_MUL A3 S9 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d48cb3;       (* riscv_SUB S9 S1 A3 *)
  0x00d484b3;       (* riscv_ADD S1 S1 A3 *)
  0x02cd06b3;       (* riscv_MUL A3 S10 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d90d33;       (* riscv_SUB S10 S2 A3 *)
  0x00d90933;       (* riscv_ADD S2 S2 A3 *)
  0x02cd86b3;       (* riscv_MUL A3 S11 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d98db3;       (* riscv_SUB S11 S3 A3 *)
  0x00d989b3;       (* riscv_ADD S3 S3 A3 *)
  0x02c706b3;       (* riscv_MUL A3 A4 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da0733;       (* riscv_SUB A4 S4 A3 *)
  0x00da0a33;       (* riscv_ADD S4 S4 A3 *)
  0x02c786b3;       (* riscv_MUL A3 A5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da87b3;       (* riscv_SUB A5 S5 A3 *)
  0x00da8ab3;       (* riscv_ADD S5 S5 A3 *)
  0x02c806b3;       (* riscv_MUL A3 A6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40db0833;       (* riscv_SUB A6 S6 A3 *)
  0x00db0b33;       (* riscv_ADD S6 S6 A3 *)
  0x02c886b3;       (* riscv_MUL A3 A7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40db88b3;       (* riscv_SUB A7 S7 A3 *)
  0x00db8bb3;       (* riscv_ADD S7 S7 A3 *)
  0x0045a603;       (* riscv_LW A2 A1 (word 4) *)
  0x02ca06b3;       (* riscv_MUL A3 S4 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d40a33;       (* riscv_SUB S4 S0 A3 *)
  0x00d40433;       (* riscv_ADD S0 S0 A3 *)
  0x02ca86b3;       (* riscv_MUL A3 S5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d48ab3;       (* riscv_SUB S5 S1 A3 *)
  0x00d484b3;       (* riscv_ADD S1 S1 A3 *)
  0x02cb06b3;       (* riscv_MUL A3 S6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d90b33;       (* riscv_SUB S6 S2 A3 *)
  0x00d90933;       (* riscv_ADD S2 S2 A3 *)
  0x02cb86b3;       (* riscv_MUL A3 S7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d98bb3;       (* riscv_SUB S7 S3 A3 *)
  0x00d989b3;       (* riscv_ADD S3 S3 A3 *)
  0x0085a603;       (* riscv_LW A2 A1 (word 8) *)
  0x02c706b3;       (* riscv_MUL A3 A4 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc0733;       (* riscv_SUB A4 S8 A3 *)
  0x00dc0c33;       (* riscv_ADD S8 S8 A3 *)
  0x02c786b3;       (* riscv_MUL A3 A5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc87b3;       (* riscv_SUB A5 S9 A3 *)
  0x00dc8cb3;       (* riscv_ADD S9 S9 A3 *)
  0x02c806b3;       (* riscv_MUL A3 A6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dd0833;       (* riscv_SUB A6 S10 A3 *)
  0x00dd0d33;       (* riscv_ADD S10 S10 A3 *)
  0x02c886b3;       (* riscv_MUL A3 A7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dd88b3;       (* riscv_SUB A7 S11 A3 *)
  0x00dd8db3;       (* riscv_ADD S11 S11 A3 *)
  0x00c5a603;       (* riscv_LW A2 A1 (word 12) *)
  0x02c906b3;       (* riscv_MUL A3 S2 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d40933;       (* riscv_SUB S2 S0 A3 *)
  0x00d40433;       (* riscv_ADD S0 S0 A3 *)
  0x02c986b3;       (* riscv_MUL A3 S3 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d489b3;       (* riscv_SUB S3 S1 A3 *)
  0x00d484b3;       (* riscv_ADD S1 S1 A3 *)
  0x0105a603;       (* riscv_LW A2 A1 (word 16) *)
  0x02cb06b3;       (* riscv_MUL A3 S6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da0b33;       (* riscv_SUB S6 S4 A3 *)
  0x00da0a33;       (* riscv_ADD S4 S4 A3 *)
  0x02cb86b3;       (* riscv_MUL A3 S7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da8bb3;       (* riscv_SUB S7 S5 A3 *)
  0x00da8ab3;       (* riscv_ADD S5 S5 A3 *)
  0x0145a603;       (* riscv_LW A2 A1 (word 20) *)
  0x02cd06b3;       (* riscv_MUL A3 S10 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc0d33;       (* riscv_SUB S10 S8 A3 *)
  0x00dc0c33;       (* riscv_ADD S8 S8 A3 *)
  0x02cd86b3;       (* riscv_MUL A3 S11 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc8db3;       (* riscv_SUB S11 S9 A3 *)
  0x00dc8cb3;       (* riscv_ADD S9 S9 A3 *)
  0x0185a603;       (* riscv_LW A2 A1 (word 24) *)
  0x02c806b3;       (* riscv_MUL A3 A6 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d70833;       (* riscv_SUB A6 A4 A3 *)
  0x00d70733;       (* riscv_ADD A4 A4 A3 *)
  0x02c886b3;       (* riscv_MUL A3 A7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d788b3;       (* riscv_SUB A7 A5 A3 *)
  0x00d787b3;       (* riscv_ADD A5 A5 A3 *)
  0x01c5a603;       (* riscv_LW A2 A1 (word 28) *)
  0x02c486b3;       (* riscv_MUL A3 S1 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d404b3;       (* riscv_SUB S1 S0 A3 *)
  0x00d40433;       (* riscv_ADD S0 S0 A3 *)
  0x0205a603;       (* riscv_LW A2 A1 (word 32) *)
  0x02c986b3;       (* riscv_MUL A3 S3 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d909b3;       (* riscv_SUB S3 S2 A3 *)
  0x00d90933;       (* riscv_ADD S2 S2 A3 *)
  0x0245a603;       (* riscv_LW A2 A1 (word 36) *)
  0x02ca86b3;       (* riscv_MUL A3 S5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40da0ab3;       (* riscv_SUB S5 S4 A3 *)
  0x00da0a33;       (* riscv_ADD S4 S4 A3 *)
  0x0285a603;       (* riscv_LW A2 A1 (word 40) *)
  0x02cb86b3;       (* riscv_MUL A3 S7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40db0bb3;       (* riscv_SUB S7 S6 A3 *)
  0x00db0b33;       (* riscv_ADD S6 S6 A3 *)
  0x02c5a603;       (* riscv_LW A2 A1 (word 44) *)
  0x02cc86b3;       (* riscv_MUL A3 S9 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dc0cb3;       (* riscv_SUB S9 S8 A3 *)
  0x00dc0c33;       (* riscv_ADD S8 S8 A3 *)
  0x0305a603;       (* riscv_LW A2 A1 (word 48) *)
  0x02cd86b3;       (* riscv_MUL A3 S11 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40dd0db3;       (* riscv_SUB S11 S10 A3 *)
  0x00dd0d33;       (* riscv_ADD S10 S10 A3 *)
  0x0345a603;       (* riscv_LW A2 A1 (word 52) *)
  0x02c786b3;       (* riscv_MUL A3 A5 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d707b3;       (* riscv_SUB A5 A4 A3 *)
  0x00d70733;       (* riscv_ADD A4 A4 A3 *)
  0x0385a603;       (* riscv_LW A2 A1 (word 56) *)
  0x02c886b3;       (* riscv_MUL A3 A7 A2 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x40d808b3;       (* riscv_SUB A7 A6 A3 *)
  0x00d80833;       (* riscv_ADD A6 A6 A3 *)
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
  0x89ce90e3;       (* riscv_BNE T4 T3 (word 4294965376) *)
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

let MLKEM_NTT_EXEC = RISCV_MK_EXEC_RULE mlkem_ntt_mc;;

needs "mlkem_native/riscv32/proofs/mlkem_ntt_loops.ml";;

(* Proof outline:

   1. The checked bytecode above fixes the exact instructions being proved.
   2. `mlkem_ntt_loops.ml` states and proves the loop theorems from the
      description `MLKEM_NTT_PROFILE` of this routine: the twiddle loads, the
      first loop (layers 1-3) and the second loop (layers 4-7). Each loop
      body is simulated once for a symbolic iteration.
   3. `RV32_MLKEM_NTT_LAYOUT_CORRECT` proves that the coefficients the two
      loops leave in memory are congruent to `forward_ntt` and bounded.
   4. The subroutine theorems add the register save and restore and the
      return. *)

let MLKEM_NTT_PROFILE =
  { mc = "mlkem_ntt_mc"; exec = MLKEM_NTT_EXEC;
    p1_head = 96; p1_steps = 89; g_steps = 239 };;

let MLKEM_NTT_SETUP = prove
 (rv32_ntt_setup_goal MLKEM_NTT_PROFILE, rv32_ntt_setup_tac MLKEM_NTT_PROFILE);;

let MLKEM_NTT_PASS1_BODY = prove
 (rv32_ntt_pass1_body_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass1_body_tac MLKEM_NTT_PROFILE);;

let MLKEM_NTT_PASS1_BACKEDGE = prove
 (rv32_ntt_pass1_backedge_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass1_backedge_tac MLKEM_NTT_PROFILE);;

let MLKEM_NTT_PASS1_EXIT = prove
 (rv32_ntt_pass1_exit_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass1_exit_tac MLKEM_NTT_PROFILE);;

let MLKEM_NTT_PASS1_LOOP = prove
 (rv32_ntt_pass1_loop_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass1_loop_tac MLKEM_NTT_PROFILE
    MLKEM_NTT_PASS1_BODY MLKEM_NTT_PASS1_BACKEDGE MLKEM_NTT_PASS1_EXIT);;

let MLKEM_NTT_PASS2_GROUP0 = prove
 (rv32_ntt_pass2_groupw_goal MLKEM_NTT_PROFILE 0,
  rv32_ntt_pass2_groupw_tac
   (prove(rv32_ntt_pass2_group_goal MLKEM_NTT_PROFILE 0,
          rv32_ntt_pass2_group_tac MLKEM_NTT_PROFILE 0)));;

let MLKEM_NTT_PASS2_GROUP1 = prove
 (rv32_ntt_pass2_groupw_goal MLKEM_NTT_PROFILE 1,
  rv32_ntt_pass2_groupw_tac
   (prove(rv32_ntt_pass2_group_goal MLKEM_NTT_PROFILE 1,
          rv32_ntt_pass2_group_tac MLKEM_NTT_PROFILE 1)));;

let MLKEM_NTT_PASS2_TAIL = prove
 (rv32_ntt_pass2_tail_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass2_tail_tac MLKEM_NTT_PROFILE);;

let MLKEM_NTT_PASS2_BODY = prove
 (rv32_ntt_pass2_body_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass2_body_tac MLKEM_NTT_PROFILE
    MLKEM_NTT_PASS2_GROUP0 MLKEM_NTT_PASS2_GROUP1 MLKEM_NTT_PASS2_TAIL);;

let MLKEM_NTT_PASS2_BACKEDGE = prove
 (rv32_ntt_pass2_backedge_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass2_backedge_tac MLKEM_NTT_PROFILE);;

let MLKEM_NTT_PASS2_EXIT = prove
 (rv32_ntt_pass2_exit_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass2_exit_tac MLKEM_NTT_PROFILE);;

let MLKEM_NTT_PASS2_LOOP = prove
 (rv32_ntt_pass2_loop_goal MLKEM_NTT_PROFILE,
  rv32_ntt_pass2_loop_tac MLKEM_NTT_PROFILE
    MLKEM_NTT_PASS2_BODY MLKEM_NTT_PASS2_BACKEDGE MLKEM_NTT_PASS2_EXIT);;

let MLKEM_NTT_CORE_CORRECT = prove
 (`!a z:int32. !x:num->int16. !pc:num.
    aligned 2 a /\ aligned 4 z /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_ntt_mc) (a,512) /\
    nonoverlapping (a,512) (z,508)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_ntt_mc /\
           read PC s = word (pc + 52) /\
           C_ARGUMENTS [a; z] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add a (word(2 * i)))) s = x i) /\
           (!i. i < 127 ==>
             read(memory :> bytes32(word_add z (word(4 * i)))) s =
             iword(EL i rv32_mlkem_ntt_zetas)))
      (\s. read PC s = word (pc + 2388) /\
           ((!i. i < 256 ==> abs(ival(x i)) <= &3328)
            ==> !i. i < 256 ==>
                  let zi = read(memory :> bytes16(word_add a (word(2 * i)))) s in
                  (ival zi == forward_ntt (ival o x) i) (mod &3329) /\
                  abs(ival zi) <= &14984))
      (MAYCHANGE [PC; T0; T1; T2; T3; T4; T5; T6; A0; A1; A2; A3; A4; A5; A6; A7;
                  S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11] ,,
       MAYCHANGE [memory :> bytes(a,512)] ,,
       MAYCHANGE [events])`,
  rv32_ntt_core_tac MLKEM_NTT_PROFILE
    MLKEM_NTT_SETUP MLKEM_NTT_PASS1_LOOP MLKEM_NTT_PASS2_LOOP);;

(* NOTE: This must be kept in sync with the CBMC specification
 * in mlkem/src/native/rv32im/src/arith_native_rv32im.h *)

let MLKEM_NTT_SUBROUTINE_CORRECT = prove
 (`!a z:int32. !x:num->int16. !pc:num.
    !stackpointer returnaddress:int32.
    aligned 2 a /\ aligned 4 z /\
    aligned 16 stackpointer /\
    aligned 4 returnaddress /\
    ALLPAIRS nonoverlapping
      [(a,512); (word_sub stackpointer (word 48),48)]
      [((word pc):int32,LENGTH mlkem_ntt_mc); (z,508)] /\
    nonoverlapping (a,512) (word_sub stackpointer (word 48),48)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_ntt_mc /\
           read PC s = word pc /\
           read SP s = stackpointer /\
           read RA s = returnaddress /\
           C_ARGUMENTS [a; z] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add a (word(2 * i)))) s = x i) /\
           (!i. i < 127 ==>
             read(memory :> bytes32(word_add z (word(4 * i)))) s =
             iword(EL i rv32_mlkem_ntt_zetas)))
      (\s. read PC s = returnaddress /\
           read SP s = stackpointer /\
           ((!i. i < 256 ==> abs(ival(x i)) <= &3328)
            ==> !i. i < 256 ==>
                  let zi = read(memory :> bytes16(word_add a (word(2 * i)))) s in
                  (ival zi == forward_ntt (ival o x) i) (mod &3329) /\
                  abs(ival zi) <= &14984))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE
        [memory :> bytes(a,512);
         memory :> bytes(word_sub stackpointer (word 48),48)])`,
  REWRITE_TAC[fst MLKEM_NTT_EXEC] THEN
  RISCV_ADD_RETURN_STACK_TAC MLKEM_NTT_EXEC
    (REWRITE_RULE[fst MLKEM_NTT_EXEC] MLKEM_NTT_CORE_CORRECT)
    `[S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11]` 48);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory-safety proof.                                    *)
(*                                                                           *)
(* We assume that RV32 MUL and MULH have operand-independent latency. The    *)
(* model therefore emits no microarchitectural timing event for them.        *)
(* ------------------------------------------------------------------------- *)

needs "s2n_bignum/riscv/proofs/consttime.ml";;
needs "mlkem_native/riscv32/proofs/consttime_aux.ml";;

let mlkem_ntt_rv32im_signature =
  ([("a","int16_t[static 256]","false");
    ("z","int32_t[static 127]","true")],
   "void",
   [("a","256",2); ("z","127",4)],
   [("a","256",2)],
   []);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    mlkem_ntt_rv32im_signature
    MLKEM_NTT_SUBROUTINE_CORRECT
    MLKEM_NTT_EXEC;;

let MLKEM_NTT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e a z pc stackpointer returnaddress.
       aligned 2 a /\
       aligned 4 z /\
       aligned 16 stackpointer /\
       aligned 4 returnaddress /\
       ALLPAIRS nonoverlapping
         [a,512; word_sub stackpointer (word 48),48]
         [word pc,LENGTH mlkem_ntt_mc; z,508] /\
       nonoverlapping (a,512) (word_sub stackpointer (word 48),48)
       ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_ntt_mc /\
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
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars MLKEM_NTT_EXEC);;
