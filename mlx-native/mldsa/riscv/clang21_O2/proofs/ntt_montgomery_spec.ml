(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/ntt_zetas_spec.ml";;

(* The low halves of p and t*(-q) cancel. Their sum carries into the
   high half exactly when the low half of p is nonzero (the SNEZ). *)
let RV32_MLD_HIGH_ADD_CANCEL_STMT =
 `!p q:int64. word_zx q:int32 = word_neg(word_zx p) ==>
    word_subword(word_add p q)(32,32):int32 =
    word_add (word_subword q (32,32))
       (word_add (word_subword p (32,32))
                 (word(bitval (~(word_zx p:int32 = word 0)))))`;;

let RV32_MLD_HIGH_ADD_CANCEL = assume_spec RV32_MLD_HIGH_ADD_CANCEL_STMT;;

let RV32_MLD_ZX_SX_32 = BITBLAST_RULE `word_zx(word_sx x:int64):int32 = x:int32`;;

let RV32_MLD_MONTGOMERY_HIGH_STMT =
 `!p:int64. let lo:int32 = word_zx p in
    word_add (riscv_mulh (word_mul lo (word 58728449)) (word 4286586879))
       (word_add (word_subword p (32,32)) (word(bitval (~(lo=word 0))))) =
    mld_montgomery_reduce p`;;

let RV32_MLD_MONTGOMERY_HIGH = assume_spec RV32_MLD_MONTGOMERY_HIGH_STMT;;

let RV32_MLD_FQMUL_STMT =
 `!x z:int32. word_add (riscv_mulh (word_mul (word_mul x z) (word 58728449))
                                    (word 4286586879))
                (word_add (riscv_mulh x z) (word(bitval (~(word_mul x z=word 0))))) =
                 mld_fqmul x z`;;

let RV32_MLD_FQMUL = assume_spec RV32_MLD_FQMUL_STMT;;
