(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_projection_tactics_spec.ml";;

(* The shared mathematical proof binds these names as variables. *)
let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_verify.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

let MLDSA_VERIFY44_MU_FIPS204_STMT =
 `!sg key mu. mu < 2 EXP 512 ==>
    (word_zx (mld_verify_status
      (mldsa_verify_mu mldsa44 (list_of_seq key 1312) (bytelist_of_num 64 mu)
        (list_of_seq sg 2420))):int32) =
      if mldsa_verify44_ok sg key mu then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY44_MU_FIPS204 = assume_spec MLDSA_VERIFY44_MU_FIPS204_STMT;;

let MLDSA_VERIFY44_HASH_FIPS204_STMT =
 `!sg key p m.
    (word_zx (mld_verify_status
      (mldsa_verify_internal mldsa44 (list_of_seq key 1312) (APPEND p m)
        (list_of_seq sg 2420))):int32) =
      if mldsa_verify44_ok sg key (mldsa_verify44_mu (word 0) key p m 0)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY44_HASH_FIPS204 = assume_spec MLDSA_VERIFY44_HASH_FIPS204_STMT;;

let MLDSA_VERIFY44_PURE_FIPS204_STMT =
 `!sg key m context.
    (word_zx (mld_verify_status
      (mldsa_verify mldsa44 (list_of_seq key 1312) m (list_of_seq sg 2420) context)):int32) =
      if 255<LENGTH context then word 0xfffffff7
      else if mldsa_verify44_ok sg key
        (mldsa_verify44_mu (word 0) key (mldsa_verify44_pure_prefix context) m 0)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY44_PURE_FIPS204 = assume_spec MLDSA_VERIFY44_PURE_FIPS204_STMT;;

let MLDSA_VERIFY44_INTERNAL_FIPS204_STMT =
 `!sg key ext p m mu. ext=word 0 \/ mu<2 EXP 512 ==>
    (word_zx (mld_verify_status
      (if ext=word 0 then
         mldsa_verify_internal mldsa44 (list_of_seq key 1312) (APPEND p m)
           (list_of_seq sg 2420)
       else mldsa_verify_mu mldsa44 (list_of_seq key 1312) (bytelist_of_num 64 mu)
           (list_of_seq sg 2420))):int32) =
      if mldsa_verify44_ok sg key (mldsa_verify44_mu ext key p m mu)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY44_INTERNAL_FIPS204 = assume_spec MLDSA_VERIFY44_INTERNAL_FIPS204_STMT;;

let MLDSA_VERIFY44_READ_MU_BOUND = MLDSA_VERIFY_READ_MU_BOUND;;

let MLDSA_VERIFY44_FIPS204_MU_TAC = MLDSA_VERIFY_FIPS204_MU_TAC;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen pre prelen pk ext sigl ml prel pkl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 2420 /\ LENGTH ml = mlen /\ LENGTH prel = prelen /\
          LENGTH pkl = 1312 /\
          mlen < 2 EXP 32 /\ prelen < 2 EXP 32 /\
          (~(word_zx ext = (word 0:int32)) ==> 64 <= mlen) /\
          ALL (nonoverlapping (word_sub stackpointer (word 29856),29856))
              [(sig,2420); (m,mlen); (pre,prelen); (pk,1312);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_verify_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; pre; word prelen; pk;
                                 ext] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,2420)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(pre,prelen)) s =
                    num_of_bytelist prel /\
                    read (memory :> bytes(pk,1312)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (if word_zx ext = (word 0:int32)
                      then mldsa_verify_internal mldsa44 pkl
                            (APPEND prel ml) sigl
                      else mldsa_verify_mu mldsa44 pkl
                            (mldsa_slice 0 64 ml) sigl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 29856),29856)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig mu pk sigl mul pkl pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 2420 /\ LENGTH mul = 64 /\ LENGTH pkl = 1312 /\
          ALL (nonoverlapping (word_sub stackpointer (word 29856),29856))
              [(sig,2420); (mu,64); (pk,1312); (word pc,libmldsa_size);
               (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_verify_extmu) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; mu; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,2420)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(mu,64)) s = num_of_bytelist mul /\
                    read (memory :> bytes(pk,1312)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (mldsa_verify_mu mldsa44 pkl mul sigl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 29856),29856)])`;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen ctx ctxlen pk sigl ml ctxl pkl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 2420 /\ LENGTH ml = mlen /\ LENGTH ctxl = ctxlen /\
          LENGTH pkl = 1312 /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          ALL (nonoverlapping (word_sub stackpointer (word 30256),30256))
              [(sig,2420); (m,mlen); (ctx,ctxlen); (pk,1312);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_verify) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,2420)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(pk,1312)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (mldsa_verify mldsa44 pkl ml sigl ctxl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 30256),30256)])`;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
