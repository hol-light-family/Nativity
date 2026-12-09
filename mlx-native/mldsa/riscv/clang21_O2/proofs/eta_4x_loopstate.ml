(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_blocks_spec.ml";;

let mldsa_rv32_eta_active = new_definition
 `mldsa_rv32_eta_active D k <=> ?j. j<4 /\ mldsa_rv32_eta_prefix_count (D j) k<256`;;

let mldsa_rv32_eta_loopstate =
  let cs=map(fun j->vsubst[mk_small_numeral j,`j:num`] `mldsa_rv32_eta_prefix_count ((D:num->bool list) j) k`)(0--3) in
  let rd r x=mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],x) and valword x=mk_icomb(`word:num->int32`,x) in
  let counts=map2(fun r c->rd r (valword c))[`S8`;`S9`;`S10`;`S11`]cs in
  let flags regs=map2(fun r c->rd r (vsubst[c,`off:num`] `word(bitval(off<256)):int32`))regs cs in
  let variant short=
    let stride=if short then 160 else 288 in
    let sources=map(fun j->vsubst[mk_small_numeral(1216+stride*j),`k:num`] `word_add sp (word k):int32`)[1;2;3] in
    let fixed=map(fun(r,n)->rd r (valword(mk_small_numeral n))) (if short then
      [`S6`,15;`S7`,255;`S5`,205;`S1`,135] else [`S6`,8;`S7`,4;`S5`,143;`S1`,255;`S2`,135]) in
    let outputs=if short then `read(memory :> bytes32(word_add sp (word 12))) s=a 0 /\
      read(memory :> bytes32(word_add sp (word 16))) s=a 1 /\ read S2 s=(a:num->int32) 2`
      else `read(memory :> bytes32(word_add sp (word 8))) s=a 0 /\
      read(memory :> bytes32(word_add sp (word 12))) s=a 1 /\ read(memory :> bytes32(word_add sp (word 16))) s=(a:num->int32) 2` in
    list_mk_conj(outputs::fixed @ flags [(if short then `T5` else `S4`);`T4`;`T3`;`A1`] @
      map2 rd [`A6`;`A7`;(if short then `T0` else `A3`)] sources) in
  new_definition(vsubst[mk_abs(`s:riscvstate`,list_mk_conj counts),`counts:riscvstate->bool`;
      mk_abs(`s:riscvstate`,variant true),`small:riscvstate->bool`;mk_abs(`s:riscvstate`,variant false),`large:riscvstate->bool`]
    `mldsa_rv32_eta_loopstate eta sp a D M k s <=>
      read SP s=sp /\ counts s /\ (if eta=2 then small s else large s) /\
      read(memory :> bytes32(word_add sp (word 20))) s=a 3 /\
      (!j. j<4 ==> read(memory :> wbytes(word_add sp (word(32+200*j)))) s=mldsa_rv32_eta_state (M j) k) /\
      (!j. j<4 ==> read(memory :> bytes(a j,4*mldsa_rv32_eta_prefix_count(D j) k)) s=
                   num_of_wordlist(mldsa_rv32_eta_prefix eta (M j) k))`);;

let mldsa_rv32_eta_frame = new_definition
 `mldsa_rv32_eta_frame eta sp (a:num->int32)=
    MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2;S3;S4;S8;S9;S10;S11] ,,
    MAYCHANGE [memory :> bytes(word_sub sp (word 336),336);memory :> bytes(word_add sp (word 24),if eta=2 then 1808 else 2192);
      memory :> bytes(a 0,1024);memory :> bytes(a 1,1024);memory :> bytes(a 2,1024);memory :> bytes(a 3,1024)]`;;
