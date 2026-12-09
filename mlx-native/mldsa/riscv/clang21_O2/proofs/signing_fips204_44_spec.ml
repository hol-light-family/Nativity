(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_public_44.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_projection.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_public_full_44.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;
needs "mldsa/model/mldsa_native_prefix.ml";;

(* SampleInBall reads the public challenge at sp+0xac20 and returns
   the signed polynomial at sp+0x7520 before the signing code's NTT. *)
let MLDSA_SIGNING_44_IMAGE_CHALLENGES_STMT =
 `!mc mf rb ea el ev. memset_full_contract mf ea el ev ==>
      rv32_mldsa44_sign_challenges mc mf rb ea el ev`;;

let MLDSA_SIGNING_44_IMAGE_CHALLENGES = assume_spec MLDSA_SIGNING_44_IMAGE_CHALLENGES_STMT;;

let mldsa44_signing_discharge_challenge wrapper =
  let args,_=strip_forall(concl wrapper) in
  let call=SPECL args wrapper in
  let premises=conjuncts(lhand(concl call)) in
  let challenge,external_calls=partition (fun p->name_of(fst(strip_comb p))="rv32_mldsa44_sign_challenges") premises in
  let contract=match challenge with [p]->p | _->failwith "expected one challenge assumption" in
  let premise=list_mk_conj external_calls in
  let facts=CONJUNCTS(ASSUME premise) in
  let bridge=PART_MATCH rand MLDSA_SIGNING_44_IMAGE_CHALLENGES contract in
  let proved=MP bridge (find(fun h->aconv(concl h)(lhand(concl bridge))) facts) in
  let rec supply t =
    if is_conj t then let a,b=dest_conj t in CONJ (supply a) (supply b)
    else find(fun h->aconv(concl h)t)(proved::facts) in
  GENL args (DISCH premise (MP call (supply(lhand(concl call)))));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT =
  mldsa44_signing_discharge_challenge
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT =
  mldsa44_signing_discharge_challenge
    MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT =
  mldsa44_signing_discharge_challenge
    MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT =
  mldsa44_signing_discharge_challenge
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT =
  mldsa44_signing_discharge_challenge
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT  = assuming_proofs (fun () ->
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT);;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT  = assuming_proofs (fun () ->
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT);;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT  = assuming_proofs (fun () ->
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT);;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT  = assuming_proofs (fun () ->
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT);;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT  = assuming_proofs (fun () ->
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen pre prelen rnd sk ext skl ml prel rndl
                 pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mlen < 2 EXP 32 /\ prelen < 2 EXP 32 /\
          LENGTH skl = 2560 /\ LENGTH ml = mlen /\ LENGTH prel = prelen /\
          LENGTH rndl = 32 /\
          (~(word_zx ext = (word 0:int32)) ==> 64 <= mlen) /\
          (!n. n < 1024
               ==> mldsa_field 3 (mldsa_slice 512 384 skl) n <= &4) /\
          PAIRWISE nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49248),49248)] /\
          ALLPAIRS nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49248),49248)]
           [(m,mlen); (pre,prelen); (rnd,32); (sk,2560);
            (word pc,libmldsa_size); (word(pc + got_memset),4);
             (word(pc + got_memcpy),4);
            (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_signature_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; pre; word prelen; rnd; sk;
                                 ext] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(pre,prelen)) s =
                    num_of_bytelist prel /\
                    read (memory :> bytes(rnd,32)) s = num_of_bytelist rndl /\
                    read (memory :> bytes(sk,2560)) s = num_of_bytelist skl)
               (\s. read PC s = returnaddress /\
                    (word_zx(C_RETURN s),read (memory :> bytes(sig,2420)) s) =
                    mld_sign_status
                     (if word_zx ext = (word 0:int32)
                      then mldsa_sign_internal mldsa44
                            (SOME (mld_max_signing_attempts 4)) skl
                            (APPEND prel ml) rndl
                      else mldsa_sign_mu mldsa44
                            (SOME (mld_max_signing_attempts 4)) skl
                            (mldsa_slice 0 64 ml) rndl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(sig,2420);
                  memory :> bytes(word_sub stackpointer (word 49248),49248)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> !sig mu sk skl mul pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          LENGTH skl = 2560 /\ LENGTH mul = 64 /\
          (!n. n < 1024
               ==> mldsa_field 3 (mldsa_slice 512 384 skl) n <= &4) /\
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
                    read (memory :> bytes(mu,64)) s = num_of_bytelist mul /\
                    read (memory :> bytes(sk,2560)) s = num_of_bytelist skl)
               (\s. read PC s = returnaddress /\
                    (word_zx(C_RETURN s) = MLD_ERR_RNG_FAIL \/
                     ?rndl. LENGTH rndl = 32 /\
                            (word_zx(C_RETURN s),read (memory :> bytes(sig,2420)) s) =
                            mld_sign_status
                             (mldsa_sign_mu mldsa44
                               (SOME (mld_max_signing_attempts 4))
                               skl mul rndl)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(sig,2420);
                  memory :> bytes(word_sub stackpointer (word 49328),49328)])`;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> !sig m mlen ctx ctxlen sk skl ml ctxl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          LENGTH skl = 2560 /\ LENGTH ml = mlen /\ LENGTH ctxl = ctxlen /\
          (!n. n < 1024
               ==> mldsa_field 3 (mldsa_slice 512 384 skl) n <= &4) /\
          PAIRWISE nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49680),49680)] /\
          ALLPAIRS nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49680),49680)]
           [(m,mlen); (ctx,ctxlen); (sk,2560); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4);
             (word(pc + got_randombytes),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_signature) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(sk,2560)) s = num_of_bytelist skl)
               (\s. read PC s = returnaddress /\
                    (ctxlen <= 255 /\
                     word_zx(C_RETURN s) = MLD_ERR_RNG_FAIL /\
                     read (memory :> bytes(sig,2420)) s = 0 \/
                     ?rndl. LENGTH rndl = 32 /\
                            (word_zx(C_RETURN s),read (memory :> bytes(sig,2420)) s) =
                            mld_sign_status
                             (mldsa_sign mldsa44
                               (SOME (mld_max_signing_attempts 4))
                               skl ml ctxl rndl)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(sig,2420);
                  memory :> bytes(word_sub stackpointer (word 49680),49680)])`;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig ph phlen ctx ctxlen rnd sk hashalg skl phl ctxl rndl HA
                 pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          phlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          LENGTH skl = 2560 /\ LENGTH phl = phlen /\ LENGTH ctxl = ctxlen /\
          LENGTH rndl = 32 /\
          HA = val(word_zx hashalg:int32) /\
          (!n. n < 1024
               ==> mldsa_field 3 (mldsa_slice 512 384 skl) n <= &4) /\
          PAIRWISE nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49648),49648)] /\
          ALLPAIRS nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49648),49648)]
           [(ph,phlen); (ctx,ctxlen); (rnd,32); (sk,2560);
            (word pc,libmldsa_size); (word(pc + got_memset),4);
             (word(pc + got_memcpy),4);
            (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s =
                    word(pc + mldsa44_signature_pre_hash_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; ph; word phlen; ctx; word ctxlen; rnd;
                                 sk; hashalg] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(ph,phlen)) s = num_of_bytelist phl /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(rnd,32)) s = num_of_bytelist rndl /\
                    read (memory :> bytes(sk,2560)) s = num_of_bytelist skl)
               (\s. read PC s = returnaddress /\
                    (~mld_prehash_valid HA phlen
                     ==> word_zx(C_RETURN s) = MLD_ERR_INVALID_ARG /\
                     read (memory :> bytes(sig,2420)) s = 0) /\
                    (mld_prehash_valid HA phlen
                     ==> (word_zx(C_RETURN s),read (memory :> bytes(sig,2420)) s) =
                         mld_sign_status
                          (hash_mldsa_sign mldsa44
                            (SOME (mld_max_signing_attempts 4))
                            skl (mld_prehash_oid HA) phl ctxl rndl)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(sig,2420);
                  memory :> bytes(word_sub stackpointer (word 49648),49648)])`;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen ctx ctxlen rnd sk skl ml ctxl rndl
                 pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          LENGTH skl = 2560 /\ LENGTH ml = mlen /\ LENGTH ctxl = ctxlen /\
          LENGTH rndl = 32 /\
          (!n. n < 1024
               ==> mldsa_field 3 (mldsa_slice 512 384 skl) n <= &4) /\
          PAIRWISE nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49712),49712)] /\
          ALLPAIRS nonoverlapping
           [(sig,2420); (word_sub stackpointer (word 49712),49712)]
           [(m,mlen); (ctx,ctxlen); (rnd,32); (sk,2560);
            (word pc,libmldsa_size); (word(pc + got_memset),4);
             (word(pc + got_memcpy),4);
            (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s =
                    word(pc + mldsa44_signature_pre_hash_shake256) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; rnd;
                                 sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(rnd,32)) s = num_of_bytelist rndl /\
                    read (memory :> bytes(sk,2560)) s = num_of_bytelist skl)
               (\s. read PC s = returnaddress /\
                    (word_zx(C_RETURN s),read (memory :> bytes(sig,2420)) s) =
                    mld_sign_status
                     (hash_mldsa_sign mldsa44
                       (SOME (mld_max_signing_attempts 4))
                       skl (mldsa_oid 12) (mldsa_h ml 64) ctxl rndl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(sig,2420);
                  memory :> bytes(word_sub stackpointer (word 49712),49712)])`;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
