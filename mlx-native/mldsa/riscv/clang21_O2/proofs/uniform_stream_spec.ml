(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_buffer_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_spec.ml";;

let MLDSA_UNIFORM_LIST_CONG_STMT =
 `!b c n. (!j. j<3*n ==> b j=c j) ==> mld_rej_uniform_list b n = mld_rej_uniform_list c n`;;

let MLDSA_UNIFORM_LIST_CONG = assume_spec MLDSA_UNIFORM_LIST_CONG_STMT;;

let MLDSA_UNIFORM_STREAM_BYTES_STMT =
 `!M k n j. j<168*n ==>
    mldsa_rv32_buffer_byte
      (mldsa_rv32_squeeze_blocks 168 (keccak_squeeze k (mld_keccak_absorb_once 168 31 34 M)) n) j =
    mld_shake128_stream 34 M (168*k+j)`;;

let MLDSA_UNIFORM_STREAM_BYTES = assume_spec MLDSA_UNIFORM_STREAM_BYTES_STMT;;

let mldsa_rv32_uniform_prefix = new_definition
 `mldsa_rv32_uniform_prefix f n =
    let l = mld_rej_uniform_list f n in list_of_seq (\i. EL i l) (MIN 256 (LENGTH l))`;;

let LENGTH_MLDSA_UNIFORM_PREFIX_STMT =
 `!f n. LENGTH(mldsa_rv32_uniform_prefix f n) = MIN 256 (LENGTH(mld_rej_uniform_list f n))`;;

let LENGTH_MLDSA_UNIFORM_PREFIX = assume_spec LENGTH_MLDSA_UNIFORM_PREFIX_STMT;;

let MLDSA_UNIFORM_PREFIX_EL_STMT =
 `!f n j. j<LENGTH(mldsa_rv32_uniform_prefix f n) ==>
    EL j (mldsa_rv32_uniform_prefix f n)=EL j (mld_rej_uniform_list f n)`;;

let MLDSA_UNIFORM_PREFIX_EL = assume_spec MLDSA_UNIFORM_PREFIX_EL_STMT;;

(* A concrete buffer comprises n three-byte candidates from position t of
   the stream. Append the words actually accepted by the machine to its
   old prefix. Saturating at 256 works also for a lane skipped entirely. *)
let MLDSA_UNIFORM_STREAM_PASS_STMT =
 `!b f t n off.
    (!j. j<3*n ==> b j=f(3*t+j)) /\ off=LENGTH(mldsa_rv32_uniform_prefix f t) ==>
    let g=mld_rej_uniform_groups 256 off b (3*n) in
    mld_rej_uniform_ctr 256 off b (3*n) = LENGTH(mldsa_rv32_uniform_prefix f (t+n)) /\
    APPEND (mldsa_rv32_uniform_prefix f t) (mld_rej_uniform_list b g) = mldsa_rv32_uniform_prefix f (t+n)`;;

let MLDSA_UNIFORM_STREAM_PASS = assume_spec MLDSA_UNIFORM_STREAM_PASS_STMT;;

let MLDSA_UNIFORM_STREAM_DONE_STMT =
 `!f k. mld_rej_uniform_terminates f /\ mld_poly_uniform_nblocks f<=k ==>
    mldsa_rv32_uniform_prefix f (280+56*k) = list_of_seq (mld_rej_uniform_poly f) 256`;;

let MLDSA_UNIFORM_STREAM_DONE = assume_spec MLDSA_UNIFORM_STREAM_DONE_STMT;;

let mldsa_rv32_uniform_words = new_definition
 `mldsa_rv32_uniform_words M i = mldsa_rv32_uniform_prefix (mld_shake128_stream 34 M) (280+56*i)`;;

let mldsa_rv32_uniform_blocks = new_definition
 `mldsa_rv32_uniform_blocks M k n = mldsa_rv32_squeeze_blocks 168 (keccak_squeeze k (mld_keccak_absorb_once 168 31 34 M)) n`;;

let MLDSA_UNIFORM_WORDS_BOUND_STMT =
 `!M i. LENGTH(mldsa_rv32_uniform_words M i)<=256`;;

let MLDSA_UNIFORM_WORDS_BOUND = assume_spec MLDSA_UNIFORM_WORDS_BOUND_STMT;;

let MLDSA_UNIFORM_INITIAL_MODEL_STMT =
 `!M. let b=mldsa_rv32_buffer_byte(mldsa_rv32_uniform_blocks M 0 5) in
       mld_rej_uniform_ctr 256 0 b 840=LENGTH(mldsa_rv32_uniform_words M 0) /\
       mld_rej_uniform_list b (mld_rej_uniform_groups 256 0 b 840)=mldsa_rv32_uniform_words M 0`;;

let MLDSA_UNIFORM_INITIAL_MODEL = assume_spec MLDSA_UNIFORM_INITIAL_MODEL_STMT;;

let MLDSA_UNIFORM_REFILL_MODEL_STMT =
 `!M i. let old=mldsa_rv32_uniform_words M i in let off=LENGTH old in
    let b=mldsa_rv32_buffer_byte(mldsa_rv32_uniform_blocks M (5+i) 1) in
    mld_rej_uniform_ctr 256 off b 168=LENGTH(mldsa_rv32_uniform_words M (i+1)) /\
    APPEND old (mld_rej_uniform_list b (mld_rej_uniform_groups 256 off b 168)) = mldsa_rv32_uniform_words M (i+1)`;;

let MLDSA_UNIFORM_REFILL_MODEL = assume_spec MLDSA_UNIFORM_REFILL_MODEL_STMT;;

let MLDSA_UNIFORM_MEMORY_APPEND_STMT =
 `!s:riscvstate a (l:int32 list) m.
   read(memory :> bytes(a,4*LENGTH l)) s=num_of_wordlist l /\
   read(memory :> bytes(word_add a (word(4*LENGTH l)),4*LENGTH m)) s=num_of_wordlist m ==>
   read(memory :> bytes(a,4*LENGTH(APPEND l m))) s=num_of_wordlist(APPEND l m)`;;

let MLDSA_UNIFORM_MEMORY_APPEND = assume_spec MLDSA_UNIFORM_MEMORY_APPEND_STMT;;

let MLDSA_UNIFORM_LANE_ACTIVE_STMT =
 `!M i. mld_rej_uniform_terminates(mld_shake128_stream 34 M) ==>
    (LENGTH(mldsa_rv32_uniform_words M i)<256 <=> i<mld_poly_uniform_nblocks(mld_shake128_stream 34 M))`;;

let MLDSA_UNIFORM_LANE_ACTIVE = assume_spec MLDSA_UNIFORM_LANE_ACTIVE_STMT;;
