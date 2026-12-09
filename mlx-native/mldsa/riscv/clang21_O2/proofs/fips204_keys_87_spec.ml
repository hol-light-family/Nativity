(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/fips204_keypair_spec.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;

let MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf mr ea el ev.
     memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev
     ==> !pk sk buf xi pc sp ra.
       aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
       aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
       LENGTH xi = 32 /\
       PAIRWISE nonoverlapping [pk,2592; sk,4896; buf,32; word_sub sp (word 72080),72080] /\
       ALLPAIRS nonoverlapping [pk,2592; sk,4896; word_sub sp (word 72080),72080]
                              [word pc,libmldsa_size; ea,el]
       ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
               (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
             read PC s = word(pc + mldsa87_keypair_internal) /\ read SP s = sp /\ read RA s = ra /\
             C_ARGUMENTS [pk;sk;buf] s /\ read (memory :> bytes(ea,el)) s = ev /\
             read (memory :> bytes(buf,32)) s = num_of_bytelist xi)
        (\s. read PC s = ra /\ C_RETURN s = word 0 /\
             read (memory :> bytes(pk,2592)) s = num_of_bytelist(FST(mldsa_keygen_internal mldsa87 xi)) /\
             read (memory :> bytes(sk,4896)) s = num_of_bytelist(SND(mldsa_keygen_internal mldsa87 xi)))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(pk,2592); memory :> bytes(sk,4896);
                    memory :> bytes(word_sub sp (word 72080),72080)])`;;

let MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

let MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf mr ea el ev.
     (memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev) /\
     randombytes_safety_contract mr ea el ev
     ==> !pk sk pc stackpointer ra buf.
       aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
       aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\ aligned 4 mr /\
       word_and (word_sub stackpointer (word 64)) (word 4294967264) = buf /\
       PAIRWISE nonoverlapping [pk,2592; sk,4896; buf,32; word_sub stackpointer (word 16),16;
                                word_sub buf (word 72080),72080] /\
       ALLPAIRS nonoverlapping [pk,2592; sk,4896; buf,32; word_sub stackpointer (word 16),16;
                                word_sub buf (word 72080),72080] [word pc,libmldsa_size; ea,el]
       ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
               (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
             read PC s = word(pc + mldsa87_keypair) /\ read SP s = stackpointer /\ read RA s = ra /\
             C_ARGUMENTS [pk;sk] s /\ read (memory :> bytes(ea,el)) s = ev)
        (\s. read PC s = ra /\ ?xi. LENGTH xi = 32 /\
             (C_RETURN s = word 0xfffffffd \/
              C_RETURN s = word 0 /\
              read (memory :> bytes(pk,2592)) s = num_of_bytelist(FST(mldsa_keygen mldsa87 xi)) /\
              read (memory :> bytes(sk,4896)) s = num_of_bytelist(SND(mldsa_keygen mldsa87 xi))))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(pk,2592); memory :> bytes(sk,4896); memory :> bytes(buf,32);
                    memory :> bytes(word_sub stackpointer (word 16),16);
                    memory :> bytes(word_sub buf (word 72080),72080)])`;;

let MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !pk sk seed xi pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH xi = 32 /\
          PAIRWISE nonoverlapping
           [(pk,2592); (sk,4896);
            (word_sub stackpointer (word 72080),72080)] /\
          ALLPAIRS nonoverlapping
           [(pk,2592); (sk,4896);
            (word_sub stackpointer (word 72080),72080)]
           [(seed,32); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_keypair_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk; seed] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(seed,32)) s = num_of_bytelist xi)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) = MLD_OK /\
                    read (memory :> bytes(pk,2592)) s =
                    num_of_bytelist(FST(mldsa_keygen_internal mldsa87 xi)) /\
                    read (memory :> bytes(sk,4896)) s =
                    num_of_bytelist(SND(mldsa_keygen_internal mldsa87 xi)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,2592); memory :> bytes(sk,4896);
                  memory :> bytes(word_sub stackpointer (word 72080),72080)])`;;

let MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> !pk sk pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          PAIRWISE nonoverlapping
           [(pk,2592); (sk,4896);
            (word_sub stackpointer (word 72160),72160)] /\
          ALLPAIRS nonoverlapping
           [(pk,2592); (sk,4896); (word_sub stackpointer (word 72160),72160)]
           [(word pc,libmldsa_size); (word(pc + got_memset),4);
            (word(pc + got_memcpy),4); (word(pc + got_randombytes),4);
             (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_keypair) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev)
               (\s. read PC s = returnaddress /\
                    ?xi. LENGTH xi = 32 /\
                         (word_zx(C_RETURN s) = MLD_OK \/
                          word_zx(C_RETURN s) = MLD_ERR_RNG_FAIL) /\
                         (word_zx(C_RETURN s) = MLD_OK
                          ==> read (memory :> bytes(pk,2592)) s =
                              num_of_bytelist(FST(mldsa_keygen mldsa87 xi)) /\
                              read (memory :> bytes(sk,4896)) s =
                              num_of_bytelist(SND(mldsa_keygen mldsa87 xi))))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,2592); memory :> bytes(sk,4896);
                  memory :> bytes(word_sub stackpointer (word 72160),72160)])`;;

let MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
