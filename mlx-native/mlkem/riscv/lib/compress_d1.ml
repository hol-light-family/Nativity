(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Round and pack eight coefficients into one FIPS 203 message byte. *)
needs "mlkem/riscv/lib/compress_group.ml";;

let rv32_compress_d1_group = rv32_compress_group 1;;
let RV32_COMPRESS_D1_PREFIX =
  RV32_COMPRESS_PREFIX_RULE 1 rv32_compress_d1_group (RV32_COMPRESS_FIELD_RULE 1);;
