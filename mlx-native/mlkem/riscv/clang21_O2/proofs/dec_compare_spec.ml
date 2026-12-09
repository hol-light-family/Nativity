(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/check_pk_compare_spec.ml";;
needs "mlkem/riscv/clang21_O2/dec_k2.ml";;
needs "mlkem/riscv/clang21_O2/dec_k3.ml";;
needs "mlkem/riscv/clang21_O2/dec_k4.ml";;

let rv32_dec_exec k =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    (el (k-2) [rv32im_mlkem_multilevel_O2_mlkem512_dec_mc;rv32im_mlkem_multilevel_O2_mlkem768_dec_mc;
               rv32im_mlkem_multilevel_O2_mlkem1024_dec_mc]) (layout_range("mlkem" ^ string_of_int(256*k) ^ "_dec"));;

needs "mlkem/riscv/lib/dec_compare.ml";;

let RV32_DEC_COMPARE_RULE k ciphertext =
  let exec = rv32_dec_exec k in
  let first = el(k-2) (if ciphertext then [0x9d10;0xd05c;0x4a54] else [0x9ba8;0xcef8;0x48f0]) in
  let regs = if k=2 || ciphertext then [`A3`; (if ciphertext then `S7` else `S6`); `A2`;`A4`;`A5`]
             else [`A4`;`S5`;`A3`;`A5`;`A6`] in
  rv32_dec_compare_rule (lhs(concl rv32im_mlkem_multilevel_O2_load1)) exec first regs;;

let MLKEM512_DEC_HASH_COMPARE = assuming_proofs (fun () -> RV32_DEC_COMPARE_RULE 2 false);;
let MLKEM512_DEC_CIPHERTEXT_COMPARE = assuming_proofs (fun () -> RV32_DEC_COMPARE_RULE 2 true);;
let MLKEM768_DEC_HASH_COMPARE = assuming_proofs (fun () -> RV32_DEC_COMPARE_RULE 3 false);;
let MLKEM768_DEC_CIPHERTEXT_COMPARE = assuming_proofs (fun () -> RV32_DEC_COMPARE_RULE 3 true);;
let MLKEM1024_DEC_HASH_COMPARE = assuming_proofs (fun () -> RV32_DEC_COMPARE_RULE 4 false);;
let MLKEM1024_DEC_CIPHERTEXT_COMPARE = assuming_proofs (fun () -> RV32_DEC_COMPARE_RULE 4 true);;
