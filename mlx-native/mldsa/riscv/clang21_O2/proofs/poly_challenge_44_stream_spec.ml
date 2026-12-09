(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_first_block_spec.ml";;

let mldsa_rv32_challenge44_state = new_definition
 `mldsa_rv32_challenge44_state challenge block =
   keccak_squeeze (block+1) (mld_shake256_state 32 challenge)`;;

let MLDSA44_CHALLENGE_ADVANCE_BLOCK_STMT =
 `!challenge block. keccak_f1600(mldsa_rv32_challenge44_state challenge block) =
                        mldsa_rv32_challenge44_state challenge (block+1)`;;

let MLDSA44_CHALLENGE_ADVANCE_BLOCK = assume_spec MLDSA44_CHALLENGE_ADVANCE_BLOCK_STMT;;

let MLDSA44_CHALLENGE_BLOCK_BYTE_STMT =
 `!challenge block cursor. cursor<136 ==>
    mld_shake256_byte 32 challenge (136*block+cursor) =
    word(((val(mldsa_rv32_challenge44_state challenge block) MOD 2 EXP 1088)
           DIV 2 EXP (8*cursor)) MOD 256)`;;

let MLDSA44_CHALLENGE_BLOCK_BYTE = assume_spec MLDSA44_CHALLENGE_BLOCK_BYTE_STMT;;

let MLDSA44_CHALLENGE_CURSOR_STMT =
 `!consumed. let pos = consumed MOD 136 + 1 in
    let cursor = if pos=136 then 0 else pos in
    cursor<136 /\ pos<=136 /\
    (consumed+1) MOD 136+1 = cursor+1 /\
    (consumed+1) DIV 136 = (if pos=136 then consumed DIV 136+1 else consumed DIV 136) /\
    136*((consumed+1) DIV 136)+cursor=consumed+1`;;

let MLDSA44_CHALLENGE_CURSOR = assume_spec MLDSA44_CHALLENGE_CURSOR_STMT;;
