(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_first_block_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

let MLDSA44_CHALLENGE_SIGNS_FROM_BLOCK_STMT =
 `!s:riscvstate a challenge.
    read(memory :> bytes(a,136)) s = num_of_bytelist(list_of_seq (mld_shake256_byte 32 challenge) 136)
    ==> (word_join (read(memory :> bytes32(word_add a (word 4))) s)
                   (read(memory :> bytes32 a) s):int64) =
         mld_poly_challenge_signs(mld_shake256_byte 32 challenge)`;;

let MLDSA44_CHALLENGE_SIGNS_FROM_BLOCK = assume_spec MLDSA44_CHALLENGE_SIGNS_FROM_BLOCK_STMT;;

let MLDSA44_CHALLENGE_ZERO_COEFFS_STMT =
 `!s:riscvstate poly i.
    read(memory :> bytes(poly,1024)) s = 0 /\ i<256
    ==> read(memory :> bytes32(word_add poly (word(4*i)))) s = word 0`;;

let MLDSA44_CHALLENGE_ZERO_COEFFS = assume_spec MLDSA44_CHALLENGE_ZERO_COEFFS_STMT;;

let MLDSA44_CHALLENGE_LOCAL_SP_STMT =
 `!base:int32. aligned 16 base ==>
     word_and (word_add base (word 336)) (word 4294967264)=word_add base (word 336) \/
     word_and (word_add base (word 336)) (word 4294967264)=word_add base (word 320)`;;

let MLDSA44_CHALLENGE_LOCAL_SP = assume_spec MLDSA44_CHALLENGE_LOCAL_SP_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_loop_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_entry_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_zero_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_return_spec.ml";;

let MLDSA_NATIVE_POLY_CHALLENGE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !poly seed challenge pc incoming ra (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 incoming /\ aligned 4 poly /\ aligned 4 mf /\ aligned 4 ra /\
    nonoverlapping (poly,1024) (word_sub incoming (word 752),752) /\
    ALLPAIRS nonoverlapping [poly,1024;word_sub incoming (word 752),752] [seed,32;word pc,libmldsa_size;ea,el] /\
    mld_poly_challenge_terminates 39 32 challenge
    ==> ?delta. !e. ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc + mldsa44_poly_challenge) /\ read SP s = incoming /\ read RA s = ra /\ C_ARGUMENTS [poly;seed] s /\
          read(memory :> bytes(seed,32)) s = challenge /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ read SP s = incoming /\
          (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s = mld_poly_challenge 39 32 challenge i) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [poly,1024;seed,32;word_sub incoming (word 752),752;word(pc + rodata_mld_KeccakF_RoundConstants),192;
                                   word(pc + got_memset),4;ea,el] [poly,1024;word_sub incoming (word 752),752])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(poly,1024);memory :> bytes(word_sub incoming (word 752),752)])`;;

let MLDSA_NATIVE_POLY_CHALLENGE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_CHALLENGE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
