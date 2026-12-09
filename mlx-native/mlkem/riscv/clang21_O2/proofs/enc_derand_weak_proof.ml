needs "mlkem/riscv/clang21_O2/proofs/enc_derand_weak_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_encrypt_weak_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_reject_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_copy_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_valid_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_safe_rule.ml";;

let rv32_enc_derand_weak_rule kind sites params k depth inner reject full goal exec gate copy body rejectth =
  let yes=ENC_DERAND_VALID_RULE ~kind ?sites k depth inner reject full exec gate copy body in
  let no=ENC_DERAND_REJECT_FIPS_RULE ~kind ?sites params k full rejectth in
  let outer,b=strip_forall full in
  let expanded=rhs(concl(REWR_CONV rv32_enc_derand_full_contract (rand b))) in
  let stmt=enc_derand_observation kind sites (list_mk_forall(outer,mk_imp(lhand b,expanded))) in
  let vs,b=strip_forall stmt in
  let traced=kind=Dec_safety in
  let ex=rand b in let all=if traced then snd(dest_exists ex) else ex in
  let args,_=strip_forall all in
  let ok=vsubst[lhs(concl params),`params:num#num#num#num#num`] `mlkem_ek_check params ek` in
  let tracevars=[`ct:int32`;`ss:int32`;`pk:int32`;`coins:int32`;`ek:byte list`;`pc:num`;`sp:int32`;`ra:int32`] in
  let choose=
    if traced then
      let ty=type_of(fst(dest_exists ex)) in
      let arm n=list_mk_comb(mk_var(n,ty),tracevars) in
      EXISTS_TAC(list_mk_abs(tracevars,mk_cond(ok,arm "success",arm "reject")))
    else ALL_TAC in
  let branch name=USE_THEN name (MP_TAC o SPECL args) THEN ANTS_TAC THENL
    [CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
     POP_ASSUM(fun flag->REWRITE_TAC[flag]) THEN DISCH_THEN MATCH_ACCEPT_TAC] in
  let combined=prove(stmt,MAP_EVERY X_GEN_TAC vs THEN DISCH_THEN(fun lib->
      ENC_GATE_BIND "success" (MP(SPECL vs yes)lib) THEN ENC_GATE_BIND "reject" (MP(SPECL vs no)lib)) THEN
    choose THEN MAP_EVERY X_GEN_TAC args THEN DISCH_TAC THEN ASM_CASES_TAC ok THENL [branch "success";branch "reject"]) in
  let th=if traced then ENC_DERAND_SAFE_RULE combined else combined in
  prove(goal,CONV_TAC(ONCE_DEPTH_CONV(REWR_CONV(if traced then rv32_enc_derand_safe_contract else rv32_enc_derand_correct_contract))) THEN
             MATCH_ACCEPT_TAC th);;

let MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK =
  prove(MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK_STMT,
   MATCH_ACCEPT_TAC(rv32_enc_derand_weak_rule
  Dec_functional None mlkem512 2 13552 11648 0x9a18
  MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK_STMT
  ENC_DERAND_K2_EXEC ENC_DERAND_K2_GATE_CORRECT ENC_DERAND_K2_COPY
  ENC_DERAND_K2_ENCRYPT_CORRECT ENC_DERAND_K2_REJECT_CORRECT));;
let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK =
  prove(MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK_STMT,
   MATCH_ACCEPT_TAC(rv32_enc_derand_weak_rule
  Dec_functional None mlkem768 3 19632 16832 0xcd60
  MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK_STMT
  ENC_DERAND_K3_EXEC ENC_DERAND_K3_GATE_CORRECT ENC_DERAND_K3_COPY
  ENC_DERAND_K3_ENCRYPT_CORRECT ENC_DERAND_K3_REJECT_CORRECT));;
let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK =
  prove(MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK_STMT,
   MATCH_ACCEPT_TAC(rv32_enc_derand_weak_rule
  Dec_functional None mlkem1024 4 26096 22400 0x4758
  MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK_STMT
  ENC_DERAND_K4_EXEC ENC_DERAND_K4_GATE_CORRECT ENC_DERAND_K4_COPY
  ENC_DERAND_K4_ENCRYPT_CORRECT ENC_DERAND_K4_REJECT_CORRECT));;

let MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK =
  prove(MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK_STMT,
   MATCH_ACCEPT_TAC(rv32_enc_derand_weak_rule
  Dec_safety None mlkem512 2 13552 11648 0x9a18
  MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK_STMT
  ENC_DERAND_K2_EXEC ENC_DERAND_K2_GATE ENC_DERAND_K2_COPY
  ENC_DERAND_K2_ENCRYPT_SAFE ENC_DERAND_K2_REJECT));;
let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK_AT_SEED_COPIES =
  prove(MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK_AT_SEED_COPIES_STMT,
   MATCH_ACCEPT_TAC(rv32_enc_derand_weak_rule
  Dec_safety (Some rv32_matrix_seed_copies) mlkem768 3 19632 16832 0xcd60
  MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK_AT_SEED_COPIES_STMT
  ENC_DERAND_K3_EXEC ENC_DERAND_K3_GATE ENC_DERAND_K3_COPY
  ENC_DERAND_K3_ENCRYPT_SAFE_AT_SEED_COPIES ENC_DERAND_K3_REJECT));;
let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK =
  prove(MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK_STMT,
   MATCH_ACCEPT_TAC(rv32_enc_derand_weak_rule
  Dec_safety None mlkem1024 4 26096 22400 0x4758
  MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK_STMT
  ENC_DERAND_K4_EXEC ENC_DERAND_K4_GATE ENC_DERAND_K4_COPY
  ENC_DERAND_K4_ENCRYPT_SAFE ENC_DERAND_K4_REJECT));;
