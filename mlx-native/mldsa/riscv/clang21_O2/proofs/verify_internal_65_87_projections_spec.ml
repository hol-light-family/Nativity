(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_api.ml";;

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates 6 5 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 49 48 (num_of_bytelist(list_of_seq sg 48)) /\
    ALL (nonoverlapping (word_sub incoming (word 0xb0c0),0xb0c0))
       [word pc,libmldsa_size;pk,1952;sig,3309;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa65_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<1952 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<3309 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = (if mldsa_verify65_ok sg key (mldsa_verify65_mu ext key p m external_mu)
                         then word 0 else word 0xfffffffa))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0xb0c0),0xb0c0)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates 6 5 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 49 48 (num_of_bytelist(list_of_seq sg 48)) /\
    ALL (nonoverlapping (word_sub incoming (word 0xb0c0),0xb0c0))
       [word pc,libmldsa_size;pk,1952;sig,3309;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa65_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<1952 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<3309 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0xb0c0),0xb0c0;
              pk,1952;sig,3309;pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64);
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0xb0c0),0xb0c0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0xb0c0),0xb0c0)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    ALL (nonoverlapping (word_sub incoming (word 0xb0c0),0xb0c0))
       [word pc,libmldsa_size;pk,1952;sig,3309;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa65_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<1952 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<3309 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = word_zx (mld_verify_status
             (if ext=word 0 then
                mldsa_verify_internal mldsa65 (list_of_seq key 1952)
                  (APPEND p m) (list_of_seq sg 3309)
              else mldsa_verify_mu mldsa65 (list_of_seq key 1952)
                  (bytelist_of_num 64 external_mu) (list_of_seq sg 3309))))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0xb0c0),0xb0c0)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates 8 7 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 60 64 (num_of_bytelist(list_of_seq sg 64)) /\
    ALL (nonoverlapping (word_sub incoming (word 0x121c0),0x121c0))
       [word pc,libmldsa_size;pk,2592;sig,4627;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa87_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<2592 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<4627 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = (if mldsa_verify87_ok sg key (mldsa_verify87_mu ext key p m external_mu)
                         then word 0 else word 0xfffffffa))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x121c0),0x121c0)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates 8 7 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 60 64 (num_of_bytelist(list_of_seq sg 64)) /\
    ALL (nonoverlapping (word_sub incoming (word 0x121c0),0x121c0))
       [word pc,libmldsa_size;pk,2592;sig,4627;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa87_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<2592 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<4627 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0x121c0),0x121c0;
              pk,2592;sig,4627;pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64);
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0x121c0),0x121c0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x121c0),0x121c0)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    ALL (nonoverlapping (word_sub incoming (word 0x121c0),0x121c0))
       [word pc,libmldsa_size;pk,2592;sig,4627;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa87_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<2592 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<4627 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = word_zx (mld_verify_status
             (if ext=word 0 then
                mldsa_verify_internal mldsa87 (list_of_seq key 2592)
                  (APPEND p m) (list_of_seq sg 4627)
              else mldsa_verify_mu mldsa87 (list_of_seq key 2592)
                  (bytelist_of_num 64 external_mu) (list_of_seq sg 4627))))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x121c0),0x121c0)])`;;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_projection_tactics_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_65_87_fips204_model_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen pre prelen pk ext sigl ml prel pkl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 3309 /\ LENGTH ml = mlen /\ LENGTH prel = prelen /\
          LENGTH pkl = 1952 /\
          mlen < 2 EXP 32 /\ prelen < 2 EXP 32 /\
          (~(word_zx ext = (word 0:int32)) ==> 64 <= mlen) /\
          ALL (nonoverlapping (word_sub stackpointer (word 45248),45248))
              [(sig,3309); (m,mlen); (pre,prelen); (pk,1952);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa65_verify_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; pre; word prelen; pk;
                                 ext] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,3309)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(pre,prelen)) s =
                    num_of_bytelist prel /\
                    read (memory :> bytes(pk,1952)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (if word_zx ext = (word 0:int32)
                      then mldsa_verify_internal mldsa65 pkl
                            (APPEND prel ml) sigl
                      else mldsa_verify_mu mldsa65 pkl
                            (mldsa_slice 0 64 ml) sigl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 45248),45248)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen pre prelen pk ext sigl ml prel pkl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 4627 /\ LENGTH ml = mlen /\ LENGTH prel = prelen /\
          LENGTH pkl = 2592 /\
          mlen < 2 EXP 32 /\ prelen < 2 EXP 32 /\
          (~(word_zx ext = (word 0:int32)) ==> 64 <= mlen) /\
          ALL (nonoverlapping (word_sub stackpointer (word 74176),74176))
              [(sig,4627); (m,mlen); (pre,prelen); (pk,2592);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_verify_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; pre; word prelen; pk;
                                 ext] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,4627)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(pre,prelen)) s =
                    num_of_bytelist prel /\
                    read (memory :> bytes(pk,2592)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (if word_zx ext = (word 0:int32)
                      then mldsa_verify_internal mldsa87 pkl
                            (APPEND prel ml) sigl
                      else mldsa_verify_mu mldsa87 pkl
                            (mldsa_slice 0 64 ml) sigl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 74176),74176)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
