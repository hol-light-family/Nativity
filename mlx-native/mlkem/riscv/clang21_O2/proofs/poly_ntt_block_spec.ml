(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_ntt_inner_spec.ml";;
needs "mlkem/riscv/lib/ntt_block.ml";;

let RV32_NTT_BLOCK_STMT = rv32_ntt_block_stmt (lhs(concl rv32im_mlkem_multilevel_O2_load1));;
let RV32_NTT_BLOCK = assuming_proofs (fun () -> RV32_NTT_BLOCK_RULE RV32_MLKEM_NTT_EXEC RV32_NTT_INNER RV32_NTT_BLOCK_STMT);;
