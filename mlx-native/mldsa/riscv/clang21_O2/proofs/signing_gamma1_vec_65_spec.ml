(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_vec_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_4x_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_scalar_65_spec.ml";;

(* The four-lane call returns before the scalar tail call. The latter
   receives the original stack pointer, return address, and nonce plus four. *)
let MLDSA_NATIVE_POLYVECL_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !d src pc stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\
    nonoverlapping (d,4096) (src,64) /\ aligned 4 d /\ aligned 4 mc /\ aligned 4 mf /\
    nonoverlapping (word_sub stackpointer (word 4480),4480) (d,5120) /\
    nonoverlapping (word_sub stackpointer (word 4480),4480) (src,64) /\
    ALLPAIRS nonoverlapping [word_sub stackpointer (word 4480),4480;d,5120] [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e seed kappa rb. kappa<65536 ==>
      ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
            read PC s = word(pc + mldsa65_polyvecl_uniform_gamma1) /\ read SP s = stackpointer /\ read RA s = ra /\
            C_ARGUMENTS [d;src;word kappa] s /\ read(memory :> bytes(src,64)) s = seed /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = ra /\
            (!i. i<1280 ==> read(memory :> bytes32(word_add d (word(4*i)))) s = mld_sign_y mld_poly_uniform_gamma1_19 seed kappa i) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_sub stackpointer (word 4480),4480;src,64;d,5120;
              word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
             [word_sub stackpointer (word 4480),4480;d,5120])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4480),4480);memory :> bytes(d,5120)])`;;

let MLDSA_NATIVE_POLYVECL_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECL_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
