(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "lib/riscv/relative.ml";;
needs "lib/layout.ml";;

let rv32_dec_api_terms locals depths k =
  let family = "mlkem" ^ string_of_int(256*k) in
  let local = el(k-2) locals and inner = el(k-2) depths in
  let nums = ["k",k;"local",local;"inner",inner;"frame",local+inner+16;"entry",layout(family ^ "_dec");
    "sklen",768*k+96;"ctlen",el(k-2) [768;1088;1568];"pkelen",384*k;"eklen",384*k+32;"hoff",768*k+32;
    "rhooff",768*k;"zoff",768*k+64] in
  vsubst((parse_term family,`params:num#num#num#num#num`)::
    map(fun (n,x)->mk_small_numeral x,mk_var(n,`:num`)) nums);;

let rv32_dec_full_stmt at image k = at k (vsubst[image,mk_var("MLKEM_IMAGE",type_of image)]
 `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
   ?f. !e ss ct sk dk c pc mr sp ra.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\
    aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
    LENGTH dk = sklen /\ LENGTH c = ctlen /\
    ((k=3 \/ k=4) ==> nonoverlapping (word 0,1) (word_sub sp (word frame),frame)) /\
    (!i j. i<k /\ j<k ==> mlkem_samplentt_terminates(APPEND (mlkem_slice rhooff 32 dk) [word j;word i])) /\
    nonoverlapping (ct,ctlen) (word pc,libmlkem_size) /\ nonoverlapping (sk,sklen) (word pc,libmlkem_size) /\
    nonoverlapping (ss,32) (word_sub sp (word frame),frame) /\
    ALLPAIRS nonoverlapping [ss,32;word_sub sp (word frame),frame] [ct,ctlen;sk,sklen;word pc,libmlkem_size;ea,el]
    ==> ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (MLKEM_IMAGE (pc:num) (val mc) (val mf) (mr:num)) /\
          read PC s = word(pc+entry) /\ read SP s=sp /\ read RA s=ra /\ C_ARGUMENTS [ss;ct;sk] s /\
          read(memory :> bytes(ct,ctlen)) s=num_of_bytelist c /\ read(memory :> bytes(sk,sklen)) s=num_of_bytelist dk /\
          read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=ra /\ C_RETURN s=(if mlkem_decaps_check params dk c then word 0 else word 0xfffffffb) /\
          (mlkem_decaps_check params dk c ==> read(memory :> bytes(ss,32)) s=num_of_bytelist(mlkem_decaps_internal params dk c)) /\
          (?e2. read events s=APPEND e2 e /\
                e2=f ss ct sk (mlkem_slice pkelen eklen dk) (mlkem_slice hoff 32 dk) pc (word_sub sp (word frame)) ra /\
                memaccess_inbounds e2 [ss,32;ct,ctlen;sk,sklen;word_sub sp (word frame),frame;
                  word(pc+got_memset),4;word(pc+got_memcpy),4;word(pc+rodata_mlk_zetas),256;
                  word(pc+rodata_mlk_KeccakF_RoundConstants),192;ea,el] [ss,32;word_sub sp (word frame),frame]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(ss,32);memory :> bytes(word_sub sp (word frame),frame)])`);;
