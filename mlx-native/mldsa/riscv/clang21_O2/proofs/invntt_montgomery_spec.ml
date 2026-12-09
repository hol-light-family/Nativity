(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/ntt_montgomery_spec.ml";;

(* The inverse transform uses MULHU plus both cross products to form
   the high half of the signed product of t and -q. *)
let RV32_MLD_MUL_2EXP32_STMT =
 `!x:int64. word_mul x (word 4294967296) = word_shl x 32`;;

let RV32_MLD_MUL_2EXP32 = assume_spec RV32_MLD_MUL_2EXP32_STMT;;

let RV32_MLD_HIGH_ADD_SHIFT_STMT =
 `!p v:int64. word_subword (word_add p (word_mul v (word 4294967296))) (32,32):int32 =
              word_add (word_subword p (32,32)) (word_zx v)`;;

let RV32_MLD_HIGH_ADD_SHIFT = assume_spec RV32_MLD_HIGH_ADD_SHIFT_STMT;;

let RV32_MLD_SX_SPLIT_STMT =
 `!t:int32. word_sx t:int64 =
    word_add (word_zx t) (word_mul (word_zx(word_ishr t 31)) (word 4294967296))`;;

let RV32_MLD_SX_SPLIT = assume_spec RV32_MLD_SX_SPLIT_STMT;;

let RV32_MLD_PRODUCT_SPLIT_STMT =
 `!a b c d:int64.
    word_mul (word_add a (word_mul b (word 4294967296)))
             (word_add c (word_mul d (word 4294967296))) =
    word_add (word_mul a c) (word_mul (word_add (word_mul a d) (word_mul b c)) (word 4294967296))`;;

let RV32_MLD_PRODUCT_SPLIT = assume_spec RV32_MLD_PRODUCT_SPLIT_STMT;;

let RV32_MLD_SIGNED_HIGH_STMT =
 `!t:int32. riscv_mulh t (word 4286586879) =
    word_add (word_add (riscv_mulhu t (word 4286586879)) (word_mul t (word 4294967295)))
             (word_mul (word_ishr t 31) (word 4286586879))`;;

let RV32_MLD_SIGNED_HIGH = assume_spec RV32_MLD_SIGNED_HIGH_STMT;;

let RV32_MLD_LOW_CANCEL_STMT =
 `!v:int32. word_mul (word_mul v (word 58728449)) (word 4286586879) = word_neg v`;;

let RV32_MLD_LOW_CANCEL = assume_spec RV32_MLD_LOW_CANCEL_STMT;;

let RV32_MLD_INV_FQMUL_STMT =
 `!x z:int32. let lo = word_mul x z in let t = word_mul lo (word 58728449) in
    let negq:int32 = word 4286586879 in let low = word_mul t negq in
    word_add
     (word_add
       (word_add (word_add (riscv_mulhu t negq) (word_mul t (word 4294967295)))
                 (word_mul (word_ishr t 31) negq))
       (riscv_mulh x z))
     (if val(word_add low lo) < val low then word 1 else word 0) = mld_fqmul x z`;;

let RV32_MLD_INV_FQMUL = assume_spec RV32_MLD_INV_FQMUL_STMT;;
