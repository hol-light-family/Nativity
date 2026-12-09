(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_extract_loop_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_xor_loop_spec.ml";;

let rv32_rej_x4_bytes_rule xor =
  let exec,loops,start,ret,name =
    if xor then RV32_REJ_XOR4_EXEC,RV32_REJ_XOR4_LOOPS,0x6ad4,0x6b78,"rv32_rej_x4_xor_trace"
    else RV32_REJ_EXTRACT4_EXEC,RV32_REJ_EXTRACT4_LOOPS,0x6a58,0x6ad0,"rv32_rej_x4_extract_trace" in
  rv32_keccak_x4_bytes_rule `rv32im_mlkem_multilevel_O2_load1` exec loops start ret name xor;;

let RV32_REJ_X4_EXTRACT = assuming_proofs (fun () -> rv32_rej_x4_bytes_rule false);;
let RV32_REJ_X4_XOR = assuming_proofs (fun () -> rv32_rej_x4_bytes_rule true);;
