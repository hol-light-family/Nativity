(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_scalar_shake_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_unpack_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_seed_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

(* Level 65 samples the fifth mask polynomial through this scalar
   routine. The halfword at byte 64 of the hash input is little endian. *)
let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !d src pc incoming ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ aligned 4 d /\
    nonoverlapping (word_sub incoming (word 1360),1360) (d,1024) /\
    nonoverlapping (word_sub incoming (word 1360),1360) (src,64) /\
    ALLPAIRS nonoverlapping [word_sub incoming (word 1360),1360;d,1024] [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e seed (nonce:int16) rb. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
           read PC s=word(pc + mldsa65_poly_uniform_gamma1) /\ read SP s=incoming /\ read RA s=ra /\ C_ARGUMENTS [d;src;word_zx nonce] s /\
           read(memory :> bytes(src,64)) s=seed /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
      (\s. let work=word_and (word_sub incoming (word 1024)) (word 4294967264) in
           read PC s=ra /\ (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s=mld_poly_uniform_gamma1_19 seed nonce j) /\
           read(memory :> bytes(word_add work (word 16),208)) s=0 /\ read(memory :> bytes(word_add work (word 224),66)) s=0 /\
           read(memory :> bytes(word_add work (word 320),680)) s=0 /\
           read events s=APPEND delta e /\ memaccess_inbounds delta
              [word_sub incoming (word 1360),1360;src,64;d,1024;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
              [word_sub incoming (word 1360),1360;d,1024])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 1360),1360);memory :> bytes(d,1024)])`;;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
