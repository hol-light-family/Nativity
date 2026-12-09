(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/fips204_pk_from_sk_spec.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;

let MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf mr ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pk sk skl pc stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
     LENGTH skl=4896 /\ nonoverlapping (pk,2592) (word_sub stackpointer (word 76368),76368) /\
     ALLPAIRS nonoverlapping [pk,2592;word_sub stackpointer (word 76368),76368] [sk,4896;word pc,libmldsa_size;ea,el] ==>
     ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
           read PC s=word(pc + mldsa87_pk_from_sk) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [pk;sk] s /\
           read(memory :> bytes(ea,el)) s=ev /\ read(memory :> bytes(sk,4896)) s=num_of_bytelist skl)
      (\s. read PC s=ra /\
           let rho = mldsa_slice 0 32 skl
                    and s1b = mldsa_slice 128 672 skl
                    and s2b = mldsa_slice 800 768 skl
                    and t0b = mldsa_slice 1568 3328 skl in
                    let s1 = \i. mldsa_poly(\j. &2 - mldsa_field 3 s1b
                                                     (256 * i + j))
                    and s2 = \i. mldsa_poly(\j. &2 - mldsa_field 3 s2b
                                                     (256 * i + j)) in
                    let t = \i. ring_add mldsa_rq
                                 (mldsa_dot 7 (mldsa_expand_a rho i) s1)
                                 (s2 i) in
                    let pk' = APPEND rho
                               (mldsa_encode 10 2048
                                 (\n. FST(mldsa_power2round
                                           (coeff (n MOD 256)
                                             (t(n DIV 256)))))) in
                    let ok =
                      ((!n. n < 1792 ==> mldsa_field 3 s1b n <= &4) /\
                       (!n. n < 2048 ==> mldsa_field 3 s2b n <= &4) /\
                       t0b = mldsa_encode 13 2048
                              (\n. &4096 - SND(mldsa_power2round
                                                (coeff (n MOD 256)
                                                  (t(n DIV 256))))) /\
                       mldsa_slice 64 64 skl = mldsa_h pk' 64) in
                    C_RETURN s = (if ok then word_zx MLD_OK else word_zx MLD_ERR_INVALID_KEY) /\
                    read (memory :> bytes(pk,2592)) s =
                    (if ok then num_of_bytelist pk' else 0))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(pk,2592);memory :> bytes(word_sub stackpointer (word 76368),76368)])`;;

let MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !pk sk skl pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH skl = 4896 /\
          nonoverlapping (pk,2592) (word_sub stackpointer (word 76368),76368) /\
          ALLPAIRS nonoverlapping
           [(pk,2592); (word_sub stackpointer (word 76368),76368)]
           [(sk,4896); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_pk_from_sk) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sk,4896)) s = num_of_bytelist skl)
               (\s. read PC s = returnaddress /\
                    let rho = mldsa_slice 0 32 skl
                    and s1b = mldsa_slice 128 672 skl
                    and s2b = mldsa_slice 800 768 skl
                    and t0b = mldsa_slice 1568 3328 skl in
                    let s1 = \i. mldsa_poly(\j. &2 - mldsa_field 3 s1b
                                                     (256 * i + j))
                    and s2 = \i. mldsa_poly(\j. &2 - mldsa_field 3 s2b
                                                     (256 * i + j)) in
                    let t = \i. ring_add mldsa_rq
                                 (mldsa_dot 7 (mldsa_expand_a rho i) s1)
                                 (s2 i) in
                    let pk' = APPEND rho
                               (mldsa_encode 10 2048
                                 (\n. FST(mldsa_power2round
                                           (coeff (n MOD 256)
                                             (t(n DIV 256)))))) in
                    let ok =
                      ((!n. n < 1792 ==> mldsa_field 3 s1b n <= &4) /\
                       (!n. n < 2048 ==> mldsa_field 3 s2b n <= &4) /\
                       t0b = mldsa_encode 13 2048
                              (\n. &4096 - SND(mldsa_power2round
                                                (coeff (n MOD 256)
                                                  (t(n DIV 256))))) /\
                       mldsa_slice 64 64 skl = mldsa_h pk' 64) in
                    word_zx(C_RETURN s) = (if ok then MLD_OK else MLD_ERR_INVALID_KEY) /\
                    read (memory :> bytes(pk,2592)) s =
                    (if ok then num_of_bytelist pk' else 0))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,2592);
                  memory :> bytes(word_sub stackpointer (word 76368),76368)])`;;

let MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
