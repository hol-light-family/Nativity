(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let rv32_keypair_ntt_noise = new_definition
 `rv32_keypair_ntt_noise eta sigma j = mlkem_ntt (mlkem_cbd eta (mlkem_prf eta sigma (word j)))`;;

let rv32_keypair_product = new_definition
 `rv32_keypair_product k rho sh r n = ring_sum mlkem_zq {j | j < k}
      (\j. fips203_multiply_ntts (mlkem_sample_ntt (APPEND rho [word j;word r])) (sh j) n)`;;

let RV32_KEYPAIR_ENCODE_VECTOR_STMT =
 `!k x c. (!j i. j < k /\ i < 256 ==> ival(x(256*j+i):int16) = c j i) /\
            (!j i. j < k /\ i < 256 ==> c j i IN ring_carrier mlkem_zq)
         ==> num_of_wordlist(MAP (word_zx:int16->12 word) (list_of_seq x (256*k))) =
             num_of_bytelist(mlkem_encode 12 (256*k) (\n. c (n DIV 256) (n MOD 256)))`;;

let RV32_KEYPAIR_ENCODE_VECTOR = assume_spec RV32_KEYPAIR_ENCODE_VECTOR_STMT;;

let RV32_KEYPAIR_ENCODE_KEYGEN_STMT =
 `!k eta eta2 du dv d rho sigma (t:num->int16) (s:num->int16).
   mlkem_g(APPEND d [word k]) = rho,sigma /\
   (!r j i. r<k /\ j<k /\ i<256 ==> mlkem_sample_ntt(APPEND rho [word j;word r]) i < &3329) /\
   (!r i. r<k /\ i<256 ==> ival(s(256*r+i)) = rv32_keypair_ntt_noise eta sigma r i) /\
   (!r i. r<k /\ i<256 ==> ival(t(256*r+i)) =
      ring_add mlkem_zq (rv32_keypair_product k rho (rv32_keypair_ntt_noise eta sigma) r i)
                        (rv32_keypair_ntt_noise eta sigma (k+r) i))
   ==> num_of_wordlist(MAP (word_zx:int16->12 word) (list_of_seq t (256*k))) +
        2 EXP (8*(384*k))*num_of_bytelist rho = num_of_bytelist(FST(kpke_keygen (k,eta,eta2,du,dv) d)) /\
       num_of_wordlist(MAP (word_zx:int16->12 word) (list_of_seq s (256*k))) =
        num_of_bytelist(SND(kpke_keygen (k,eta,eta2,du,dv) d))`;;

let RV32_KEYPAIR_ENCODE_KEYGEN = assume_spec RV32_KEYPAIR_ENCODE_KEYGEN_STMT;;

let RV32_KEYPAIR_MATRIX_BOUNDS_STMT =
 `!b i. mlkem_samplentt_terminates b /\ i<256 ==>
          &0 <= mlkem_sample_ntt b i /\ mlkem_sample_ntt b i < &3329`;;

let RV32_KEYPAIR_MATRIX_BOUNDS = assume_spec RV32_KEYPAIR_MATRIX_BOUNDS_STMT;;

let rv32_keypair_scoef = new_definition
 `rv32_keypair_scoef eta sigma i = rv32_keypair_ntt_noise eta sigma (i DIV 256) (i MOD 256)`;;

let rv32_keypair_tcoef = new_definition
 `rv32_keypair_tcoef k eta rho sigma i =
    ring_add mlkem_zq (rv32_keypair_product k rho (rv32_keypair_ntt_noise eta sigma) (i DIV 256) (i MOD 256))
                      (rv32_keypair_ntt_noise eta sigma (k + i DIV 256) (i MOD 256))`;;

let RV32_KEYPAIR_COEF_BOUNDS_STMT =
 `(!eta sigma i. rv32_keypair_scoef eta sigma i IN ring_carrier mlkem_zq) /\
   (!k eta rho sigma i. rv32_keypair_tcoef k eta rho sigma i IN ring_carrier mlkem_zq)`;;

let RV32_KEYPAIR_COEF_BOUNDS = assume_spec RV32_KEYPAIR_COEF_BOUNDS_STMT;;

let RV32_KEYPAIR_CANONICAL_WORD_STMT =
 `!v. v IN ring_carrier mlkem_zq ==> ival(iword v:int16) = v /\ v rem &3329 = v`;;

let RV32_KEYPAIR_CANONICAL_WORD = assume_spec RV32_KEYPAIR_CANONICAL_WORD_STMT;;

let RV32_KEYPAIR_PACKED_STMT =
 `!k eta eta2 du dv d rho sigma.
   mlkem_g(APPEND d [word k]) = rho,sigma /\
   (!r j. r<k /\ j<k ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) ==>
   let s = list_of_seq (\i. iword(rv32_keypair_scoef eta sigma i):int16) (256*k) in
   let t = list_of_seq (\i. iword(rv32_keypair_tcoef k eta rho sigma i):int16) (256*k) in
   (LENGTH s = 256*k /\ ALL (\x. val x<4096) s) /\ (LENGTH t = 256*k /\ ALL (\x. val x<4096) t) /\
   num_of_wordlist(MAP (word_zx:int16->12 word) t) + 2 EXP (8*(384*k))*num_of_bytelist rho =
     num_of_bytelist(FST(kpke_keygen (k,eta,eta2,du,dv) d)) /\
   num_of_wordlist(MAP (word_zx:int16->12 word) s) = num_of_bytelist(SND(kpke_keygen (k,eta,eta2,du,dv) d))`;;

let RV32_KEYPAIR_PACKED = assume_spec RV32_KEYPAIR_PACKED_STMT;;

let RV32_KEYPAIR_REDUCED_SUM_STMT =
 `!p h m y:int. (m == &169*p) (mod &3329) /\ (y == h) (mod &3329) ==>
                 (&65536*m+y) rem &3329 = ring_add mlkem_zq p h`;;

let RV32_KEYPAIR_REDUCED_SUM = assume_spec RV32_KEYPAIR_REDUCED_SUM_STMT;;

let RV32_KEYPAIR_FLATTEN_STMT =
 `!k (P:num->num->num->bool).
     (!r j. r<k /\ j<256 ==> P (256*r+j) r j) ==>
     !i. i<256*k ==> P i (i DIV 256) (i MOD 256)`;;

let RV32_KEYPAIR_FLATTEN = assume_spec RV32_KEYPAIR_FLATTEN_STMT;;

let RV32_KEYPAIR_FLATTEN_PAIRS_STMT =
 `!k (P:num->num->num->bool).
     (!r j. r<k /\ j<128 ==> P (256*r+2*j) r (2*j) /\ P (256*r+2*j+1) r (2*j+1)) ==>
     !i. i<256*k ==> P i (i DIV 256) (i MOD 256)`;;

let RV32_KEYPAIR_FLATTEN_PAIRS = assume_spec RV32_KEYPAIR_FLATTEN_PAIRS_STMT;;

let rv32_keypair_mword = new_definition
 `rv32_keypair_mword rho r i:int16 =
     iword(mlkem_sample_ntt(APPEND rho [word(i DIV 256);word r]) (i MOD 256))`;;

let RV32_KEYPAIR_MATRIX_WORD_STMT =
 `!k rho. (!r j. r<k /\ j<k ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) ==>
   (!r i. r<k /\ i<256*k ==> abs(ival(rv32_keypair_mword rho r i)) <= &4096) /\
   (!r j i. r<k /\ j<k /\ i<256 ==>
     ival(rv32_keypair_mword rho r (256*j+i)) = mlkem_sample_ntt(APPEND rho [word j;word r]) i)`;;

let RV32_KEYPAIR_MATRIX_WORD = assume_spec RV32_KEYPAIR_MATRIX_WORD_STMT;;
