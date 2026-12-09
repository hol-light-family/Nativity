(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_mulcache_compute_spec.ml";;

let rv32_polyvec_mulcache_stmt k full functional =
  let at = vsubst [mk_small_numeral k,`k:num`;mk_small_numeral(256*k),`n:num`;
    mk_small_numeral(512*k),`size:num`;
    mk_small_numeral(layout("mlkem" ^ string_of_int(256*k) ^ "_polyvec_mulcache_compute")),`entry:num`] in
  let pre = [`ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr)`;
    `read PC s = word(pc+entry)`;`read RA s = ra`;`read SP s = stackpointer`;`C_ARGUMENTS [r;a] s`] @
    (if functional then [`!i. i < n ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i`] else []) @
    (if full then [`read events s = e`] else []) in
  let post = [`read PC s = ra`] @ (if functional then
    [`!j. j < k ==> !i. i < 128 ==>
        let v = read(memory :> bytes16(word_add r (word(256*j+2*i)))) s in
        (ival v == mulcache (\u. ival(x(256*j+u):int16)) i) (mod &3329) /\ abs(ival v) <= &3328`] else []) @
    (if full then [`?es. read events s = APPEND es e /\ es = f r a pc (word_sub stackpointer (word 16)) (ra:int32) /\
      memaccess_inbounds es [a,size;r,n;word(pc+rodata_mlk_zetas),256;word_sub stackpointer (word 16),16]
                            [r,n;word_sub stackpointer (word 16),16]`] else []) in
  let state cs = mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let clause = at(vsubst[state pre,`P:riscvstate->bool`;state post,`Q:riscvstate->bool`]
   `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 2 a /\ aligned 16 stackpointer /\ aligned 4 (ra:int32) /\
    PAIRWISE nonoverlapping [r,n; a,size; word_sub stackpointer (word 16),16] /\
    ALLPAIRS nonoverlapping [r,n; word_sub stackpointer (word 16),16] [word pc,libmlkem_size]
    ==> ensures riscv P Q (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(r,n);memory :> bytes(word_sub stackpointer (word 16),16)])`) in
  let params = (if full then [`e:(32 address_uarch_event)list`] else []) @ [`r:int32`;`a:int32`] @
    (if functional then [`x:num->int16`] else []) @
    [`pc:num`;`mc:num`;`mf:num`;`mr:num`;`stackpointer:int32`;`ra:int32`] in
  let stmt = list_mk_forall(params,clause) in
  if full then mk_exists(`f:int32->int32->num->int32->int32->(32 address_uarch_event)list`,stmt) else stmt;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_polyvec_mulcache_stmt 2 true true;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_polyvec_mulcache_stmt 2 false true;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_polyvec_mulcache_stmt 2 true false;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_polyvec_mulcache_stmt 3 true true;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_polyvec_mulcache_stmt 3 false true;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_polyvec_mulcache_stmt 3 true false;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_polyvec_mulcache_stmt 4 true true;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_polyvec_mulcache_stmt 4 false true;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_polyvec_mulcache_stmt 4 true false;;
let MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
