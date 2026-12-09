(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_exec.ml";;
needs "mlkem/riscv/lib/invntt_butterfly.ml";;

let RV32_INVNTT_BUTTERFLY_STMT = rv32_invntt_butterfly_stmt (lhs(concl rv32im_mlkem_multilevel_O2_load1));;
let RV32_INVNTT_BUTTERFLY = assuming_proofs (fun () -> RV32_INVNTT_BUTTERFLY_RULE RV32_MLKEM_INVNTT_EXEC RV32_INVNTT_BUTTERFLY_STMT);;
