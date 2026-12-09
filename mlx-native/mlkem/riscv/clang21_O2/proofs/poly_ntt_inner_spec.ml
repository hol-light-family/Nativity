(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_ntt_butterfly_spec.ml";;
needs "mlkem/riscv/lib/ntt_inner.ml";;

let RV32_NTT_INNER_STMT = rv32_ntt_inner_stmt (lhs(concl rv32im_mlkem_multilevel_O2_load1));;
let RV32_NTT_INNER = assuming_proofs (fun () -> RV32_NTT_INNER_RULE RV32_MLKEM_NTT_EXEC RV32_NTT_BUTTERFLY RV32_NTT_INNER_STMT);;
