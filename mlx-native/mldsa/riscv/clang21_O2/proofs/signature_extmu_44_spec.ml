(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_public_44_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT  = assuming_proofs (fun () ->
  mldsa_sign44_native_public MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT
    (prove(mldsa_sign44_native_wrapper_template MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
       MLDSA_EXTMU_FULL_TAC MLDSA_SIGNING_EXTMU_EXEC (layout "mldsa44_signature_extmu") (layout "mldsa44_signature_internal") rv32_mldsa44_native_extmu_core)));;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT  = assuming_proofs (fun () ->
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT  = assuming_proofs (fun () ->
  mldsa_signing_public_projection true MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> !sig mu sk skb MU pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          mld_matrix_terminates 4 4 (mld_sk_rho skb) /\
          (!RND. RND < 2 EXP 256
                 ==> mld_sign_terminates_44 skb MU RND) /\
          PAIRWISE nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49328),49328)] /\
          ALLPAIRS nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49328),49328)]
           [(mu,64); (sk,2560); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4);
             (word(pc + got_randombytes),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_signature_extmu) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; mu; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(mu,64)) s = MU /\
                    (!j. j < 2560
                         ==> read(memory :> bytes8(word_add sk (word j))) s =
                             skb j))
               (\s. read PC s = returnaddress /\
                    ?RND.
                      RND < 2 EXP 256 /\
                      (C_RETURN s = word 4294967293 \/
                       C_RETURN s =
                       (if mld_sign_ok_44 skb MU RND then word 0
                        else word 4294967292) /\
                       (!t. t < 2420
                            ==> read(memory :> bytes8
                                      (word_add sig (word t))) s =
                                mld_sign_sig_44 skb MU RND t)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(sig,2420);
                  memory :> bytes(word_sub stackpointer (word 49328),49328)])`;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> exists f_events.
          forall e sig mu sk skb MU pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          mld_matrix_terminates 4 4 (mld_sk_rho skb) /\
          (!RND. RND < 2 EXP 256
                 ==> mld_sign_terminates_44 skb MU RND) /\
          PAIRWISE nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49328),49328)] /\
          ALLPAIRS nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49328),49328)]
           [(mu,64); (sk,2560); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4);
             (word(pc + got_randombytes),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_signature_extmu) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; mu; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(mu,64)) s = MU /\
                    (!j. j < 2560
                         ==> read(memory :> bytes8(word_add sk (word j))) s =
                             skb j) /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    ?RND.
                      RND < 2 EXP 256 /\
                      (C_RETURN s = word 4294967293 \/
                       C_RETURN s =
                       (if mld_sign_ok_44 skb MU RND then word 0
                        else word 4294967292) /\
                       (!t. t < 2420
                            ==> read(memory :> bytes8
                                      (word_add sig (word t))) s =
                                mld_sign_sig_44 skb MU RND t)) /\
                      (exists e2.
                        read events s = APPEND e2 e /\
                        e2 = f_events sig mu sk (mld_sk_rho skb) (C_RETURN s)
                             (mld_sign_declass_44 skb MU RND) mf mc mr
                             pc (word_sub stackpointer (word 49328))
                             returnaddress /\
                        memaccess_inbounds e2
                         [sig,2420; mu,64; sk,2560;
                          word_sub stackpointer (word 49328),49328;
                          word(pc + got_memset),4; word(pc + got_memcpy),4;
                          word(pc + got_randombytes),4; ea,el;
                          word(pc + rodata_mld_KeccakF_RoundConstants),192;
                          word(pc + rodata_mld_zetas),1024]
                         [sig,2420;
                          word_sub stackpointer (word 49328),49328]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(sig,2420);
                  memory :> bytes(word_sub stackpointer (word 49328),49328)])`;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> exists f_events.
          forall e sig mu sk skb MU pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          mld_matrix_terminates 4 4 (mld_sk_rho skb) /\
          (!RND. RND < 2 EXP 256
                 ==> mld_sign_terminates_44 skb MU RND) /\
          PAIRWISE nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49328),49328)] /\
          ALLPAIRS nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49328),49328)]
           [(mu,64); (sk,2560); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4);
             (word(pc + got_randombytes),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_signature_extmu) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; mu; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(mu,64)) s = MU /\
                    (!j. j < 2560
                         ==> read(memory :> bytes8(word_add sk (word j))) s =
                             skb j) /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    ?RND.
                      RND < 2 EXP 256 /\
                      (C_RETURN s = word 0
                       ==> !t. t < 2420
                               ==> read(memory :> bytes8
                                         (word_add sig (word t))) s =
                                   mld_sign_sig_44 skb MU RND t) /\
                      (exists e2.
                        read events s = APPEND e2 e /\
                        e2 = f_events sig mu sk (mld_sk_rho skb) (C_RETURN s)
                             (mld_sign_declass_44 skb MU RND) mf mc mr
                             pc (word_sub stackpointer (word 49328))
                             returnaddress /\
                        memaccess_inbounds e2
                         [sig,2420; mu,64; sk,2560;
                          word_sub stackpointer (word 49328),49328;
                          word(pc + got_memset),4; word(pc + got_memcpy),4;
                          word(pc + got_randombytes),4; ea,el;
                          word(pc + rodata_mld_KeccakF_RoundConstants),192;
                          word(pc + rodata_mld_zetas),1024]
                         [sig,2420;
                          word_sub stackpointer (word 49328),49328]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(sig,2420);
                  memory :> bytes(word_sub stackpointer (word 49328),49328)])`;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
