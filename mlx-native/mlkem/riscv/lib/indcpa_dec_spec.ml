(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "lib/layout.ml";;

let indcpa_dec_terms k =
  let du,dv = if k=4 then 11,5 else 10,4 in
  let level = string_of_int(256*k) in
  let numbers = ["depth",1280*k+1152; "dklen",384*k; "ctlen",32*(k*du+dv);
    "ubytes",32*k*du; "vbytes",32*dv; "du",du; "dv",dv; "count",256*k;
    "uhalf",1 lsl (du-1); "ufields",1 lsl du; "vhalf",1 lsl (dv-1); "vfields",1 lsl dv;
    "entry",layout("mlkem" ^ level ^ "_indcpa_dec")] in
  vsubst ((parse_term("mlkem" ^ level),`params:num#num#num#num#num`)::
          map (fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`)) numbers);;

let indcpa_dec_image_stmt image k = let at = indcpa_dec_terms k o vsubst[image,`image:num->num->num->num->(int32#byte list)list`] in at
 `!mf ea el ev. memset_safety_contract mf ea el ev ==>
    ?f. !e m c sk dk ct pc mc mr sp ra.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\
      aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ LENGTH dk = dklen /\ LENGTH ct = ctlen /\
      nonoverlapping (c,ctlen) (word pc,libmlkem_size) /\
      nonoverlapping (sk,dklen) (word pc,libmlkem_size) /\
      nonoverlapping (m,32) (word_sub sp (word depth),depth) /\
      ALLPAIRS nonoverlapping [m,32;word_sub sp (word depth),depth]
        [c,ctlen;sk,dklen;word pc,libmlkem_size;ea,el]
      ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs) ((image:num->num->num->num->(int32#byte list)list) pc mc (val mf) mr) /\
               read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\ C_ARGUMENTS [m;c;sk] s /\
               read(memory :> bytes(ea,el)) s = ev /\ read(memory :> bytes(c,ctlen)) s = num_of_bytelist ct /\
               read(memory :> bytes(sk,dklen)) s = num_of_bytelist dk /\ read events s = e)
          (\s. read PC s = ra /\ C_RETURN s = word 0 /\
               read(memory :> bytes(m,32)) s = num_of_bytelist(kpke_decrypt params dk ct) /\
               (?e2. read events s = APPEND e2 e /\ e2 = f m c sk pc sp ra /\
                     memaccess_inbounds e2 [m,32;c,ctlen;sk,dklen;word_sub sp (word depth),depth;
                         word(pc+got_memset),4;ea,el;word(pc+rodata_mlk_zetas),256]
                       [m,32;word_sub sp (word depth),depth]))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(m,32);memory :> bytes(word_sub sp (word depth),depth)])`;;
