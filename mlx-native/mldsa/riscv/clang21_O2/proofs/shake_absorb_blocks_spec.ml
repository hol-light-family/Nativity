(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_fips202.ml";;

(* The first XOR and permutation complete a block. Removing that block
   from the input, then running n more, agrees with the indexed FIPS 202
   absorb model. The identity below also supplies the final partial block. *)
let MLDSA_RV32_ABSORB_BLOCK_DIGIT_STMT =
 `!r M n. (M DIV 2 EXP (8*r)) DIV 2 EXP (8*r*n) = M DIV 2 EXP (8*r*SUC n)`;;

let MLDSA_RV32_ABSORB_BLOCK_DIGIT = assume_spec MLDSA_RV32_ABSORB_BLOCK_DIGIT_STMT;;

let MLDSA_RV32_ABSORB_BLOCKS_STEP_STMT =
 `!r M (S:1600 word) n.
    mld_keccak_absorb_blocks r (keccak_f1600(word_xor S (word(M MOD 2 EXP (8*r)))))
      (M DIV 2 EXP (8*r)) n = mld_keccak_absorb_blocks r S M (SUC n)`;;

let MLDSA_RV32_ABSORB_BLOCKS_STEP = assume_spec MLDSA_RV32_ABSORB_BLOCKS_STEP_STMT;;

let MLDSA_RV32_ABSORB_AFTER_FIRST_STMT =
 `!r pos len M (S:1600 word).
    0<r /\ pos<=r /\ r-pos<=len ==>
    mld_keccak_absorb r S pos len M =
    mld_keccak_absorb r
     (keccak_f1600(word_xor S (word(2 EXP (8*pos)*(M MOD 2 EXP (8*(r-pos)))))))
     0 (len-(r-pos)) (M DIV 2 EXP (8*(r-pos)))`;;

let MLDSA_RV32_ABSORB_AFTER_FIRST = assume_spec MLDSA_RV32_ABSORB_AFTER_FIRST_STMT;;

let MLDSA_RV32_ABSORB_PREFIX_TAIL_STMT =
 `!s:riscvstate a len take M. take<=len /\ read(memory :> bytes(a,len)) s = M ==>
    read(memory :> bytes(a,take)) s = M MOD 2 EXP (8*take) /\
    read(memory :> bytes(word_add a (word take),len-take)) s = M DIV 2 EXP (8*take)`;;

let MLDSA_RV32_ABSORB_PREFIX_TAIL = assume_spec MLDSA_RV32_ABSORB_PREFIX_TAIL_STMT;;

let MLDSA_RV32_ABSORB_ZERO_TAIL_STMT =
 `!r len M (S:1600 word). 0<r /\ M<2 EXP (8*len) ==>
    mld_keccak_absorb r S 0 len M =
      (word_xor (mld_keccak_absorb_blocks r S M (len DIV r))
                (word(M DIV 2 EXP (8*(r*(len DIV r))))),len-r*(len DIV r))`;;

let MLDSA_RV32_ABSORB_ZERO_TAIL = assume_spec MLDSA_RV32_ABSORB_ZERO_TAIL_STMT;;
