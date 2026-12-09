(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/dec_compare_spec.ml";;
needs "mlkem/riscv/lib/dec_select.ml";;

let RV32_DEC_SELECT_RULE k =
  rv32_dec_select_rule (lhs(concl rv32im_mlkem_multilevel_O2_load1))
    (rv32_dec_exec k) (el (k-2) [0x9ee0;0xd22c;0x4c24]) `S2` (if k=2 then `S4` else `S3`);;

let MLKEM512_DEC_SELECT = assuming_proofs (fun () -> RV32_DEC_SELECT_RULE 2);;
let MLKEM768_DEC_SELECT = assuming_proofs (fun () -> RV32_DEC_SELECT_RULE 3);;
let MLKEM1024_DEC_SELECT = assuming_proofs (fun () -> RV32_DEC_SELECT_RULE 4);;
