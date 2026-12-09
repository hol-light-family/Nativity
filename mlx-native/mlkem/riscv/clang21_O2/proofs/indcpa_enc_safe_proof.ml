needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_safe_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_body_safe_spec.ml";;

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_abi_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_rule.ml";;

let rv32_indcpa_enc_safe_rule k full goal =
  let with_seed=if k=3 then rv32_indcpa_enc_seed_sites_stmt else I in
  let stmt=with_seed(dec_safe_stmt full [] (fun q->[hd q;el 1 q;last q])) in
  let body=el(k-2) RV32_INDCPA_ENC_BODY_SAFE in
  let vars,b=strip_forall stmt in let f,all=dest_exists(rand b) in let args,_=strip_forall all in
  let variants=map(fun extra->rv32_indcpa_enc_abi_rule k extra stmt body) [0;16] in
  let machine=rv32_indcpa_enc_full_rule k stmt variants in
  let bytes=prove
   (`!a (s:riscvstate). num_of_bytelist(bytelist_of_num 32 (read(memory :> bytes(a,32)) s)) =
          read(memory :> bytes(a,32)) s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM;READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[READ_BYTES_BOUND_ALT]) in
  let hidden=[`m:byte list`;`r:byte list`] in
  let mem a=vsubst[a,`a:int32`] `bytelist_of_num 32 (read(memory :> bytes(a,32)) s0)` in
  prove(goal,MAP_EVERY X_GEN_TAC vars THEN DISCH_THEN(fun lib->
    X_CHOOSE_THEN f (fun call->
      EXISTS_TAC f THEN MAP_EVERY X_GEN_TAC(subtract args hidden) THEN STRIP_TAC THEN
      REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:riscvstate` THEN STRIP_TAC THEN
      MP_TAC(SPECL(map(fun v->if v=hd hidden then mem `msg:int32`
                              else if v=last hidden then mem `coins:int32` else v)args)call) THEN
      ASM_REWRITE_TAC[LENGTH_BYTELIST_OF_NUM;ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:riscvstate`) THEN
      ASM_SIMP_TAC[bytes]) (MP(SPECL vars machine)lib)));;

let MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  prove(MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
   MATCH_ACCEPT_TAC(rv32_indcpa_enc_safe_rule 2
  MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
  MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT));;
let MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES =
  prove(MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES_STMT,
   MATCH_ACCEPT_TAC(rv32_indcpa_enc_safe_rule 3
  MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
  MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES_STMT));;
let MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  prove(MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
   MATCH_ACCEPT_TAC(rv32_indcpa_enc_safe_rule 4
  MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
  MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT));;
