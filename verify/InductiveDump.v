(** * Stage-0 instrumentation: dump the rule chain mxdys' Inductive decider finds.

    The extracted [decider] only prints a verdict ("nonhalting" / "halts at").
    For the BBB(4) residue that verdict is worth nothing on its own -- [~halts]
    moves D_remaining by zero.  What we need is the EXACT FORWARD MODEL: the
    chain of [multistep_expr] rules, the states carried by their
    [config_expr] endpoints (liveness), and the [nat_expr] count language they
    require (our measured overflow wall).

    This file adds no axioms and proves nothing; it is pure instrumentation
    over the data [hlin_layers_steps] already returns.  Everything here is
    UNTRUSTED reporting -- it never participates in a proof. *)

Require Export Ascii String.
Require Export PeanoNat NArith ZArith.
Require Import Lists.List. Import ListNotations.
From BusyCoq Require Import Inductive BBinf Inductive_inf.

Open Scope string.
Open Scope list.

(* ------------------------------------------------------------------ *)
(* Small printing helpers                                              *)
(* ------------------------------------------------------------------ *)

Definition pos_to_str (i:positive) : string := N_to_str (Npos i).

Definition Z_to_str (z:Z) : string :=
  match z with
  | Z0 => "0"
  | Zpos p => N_to_str (Npos p)
  | Zneg p => "-" ++ N_to_str (Npos p)
  end.

Definition dir_to_str (d:dir) : string :=
  match d with L => "L" | R => "R" end.

Fixpoint syms_to_str (l:list BBinf.Sym) : string :=
  match l with
  | [] => ""
  | x::t => N_to_str x ++ syms_to_str t
  end.

Definition brk (l:list BBinf.Sym) : string := "[" ++ syms_to_str l ++ "]".

(* ------------------------------------------------------------------ *)
(* Printers for the expression language                                *)
(* ------------------------------------------------------------------ *)

Fixpoint nat_expr_str (x:nat_expr) : string :=
  match x with
  | from_nat n => N_to_str n
  | nat_add a b => "(+ " ++ nat_expr_str a ++ " " ++ nat_expr_str b ++ ")"
  | nat_mul a b => "(* " ++ nat_expr_str a ++ " " ++ nat_expr_str b ++ ")"
  | nat_powsum k n => "(powsum " ++ N_to_str k ++ " " ++ nat_expr_str n ++ ")"
  | nat_powsum2 k n => "(powsum2 " ++ N_to_str k ++ " " ++ nat_expr_str n ++ ")"
  | nat_var i => "v" ++ pos_to_str i
  | nat_ivar => "i"
  end.

Fixpoint seg_expr_str (x:seg_expr) : string :=
  match x with
  | seg_nil => "nil"
  | seg_sym a => N_to_str a
  | seg_block a => brk a
  | seg_concat a b => seg_expr_str a ++ "." ++ seg_expr_str b
  | seg_repeat a n => "(" ++ seg_expr_str a ++ ")^" ++ nat_expr_str n
  | seg_arithseq a n => "(arithseq{" ++ nat_expr_str n ++ "})"
  | seg_var i => "s" ++ pos_to_str i
  end.

Fixpoint side_expr_str (x:side_expr) : string :=
  match x with
  | side_0inf => "0^inf"
  | side_var i => "S" ++ pos_to_str i
  | side_concat a b => seg_expr_str a ++ "." ++ side_expr_str b
  | side_binary d1 n => "(binary " ++ brk d1 ++ " " ++ nat_expr_str n ++ ")"
  | side_binary_Pos c n =>
      let '(a,b,c') := c in
      "(binaryPos " ++ brk a ++ brk b ++ brk c' ++ " " ++ nat_expr_str n ++ ")"
  | side_3ary_Pos c n =>
      let '(a,b,c',d,e) := c in
      "(3aryPos " ++ brk a ++ brk b ++ brk c' ++ brk d ++ brk e ++ " " ++ nat_expr_str n ++ ")"
  | side_binary_dec c len n1 n2 =>
      let '(a,b,c') := c in
      "(binaryDec " ++ brk a ++ brk b ++ brk c' ++ " " ++ nat_expr_str len ++ " "
                    ++ nat_expr_str n1 ++ " " ++ nat_expr_str n2 ++ ")"
  | side_BL c n =>
      let '(a,b,c',d) := c in
      "(BL " ++ brk a ++ brk b ++ brk c' ++ brk d ++ " " ++ nat_expr_str n ++ ")"
  end.

Definition config_expr_str (c:config_expr) : string :=
  let '(l,r,q,d) := c in
  match d with
  | R => side_expr_str l ++ " {" ++ N_to_str q ++ "}> " ++ side_expr_str r
  | L => side_expr_str l ++ " <{" ++ N_to_str q ++ "} " ++ side_expr_str r
  end.

Definition prop0_expr_str (x:prop0_expr) : string :=
  match x with
  | nat_eq a b => "nat_eq " ++ nat_expr_str a ++ " = " ++ nat_expr_str b
  | seg_eq a b => "seg_eq " ++ seg_expr_str a ++ " = " ++ seg_expr_str b
  | side_eq a b => "side_eq " ++ side_expr_str a ++ " = " ++ side_expr_str b
  | config_eq a b => "config_eq " ++ config_expr_str a ++ " = " ++ config_expr_str b
  | seg_rw a b => "seg_rw " ++ seg_expr_str a ++ " ~> " ++ seg_expr_str b
  | side_rw a b => "side_rw " ++ side_expr_str a ++ " ~> " ++ side_expr_str b
  | config_rw a b => "config_rw " ++ config_expr_str a ++ " ~> " ++ config_expr_str b
  | false_prop0 => "FALSE"
  | multistep_expr a b n =>
      "STEP " ++ config_expr_str a ++ "  -->(" ++ nat_expr_str n ++ ")  " ++ config_expr_str b
  | multistep_lb_expr a b n =>
      "STEPLB " ++ config_expr_str a ++ "  -->(>=" ++ nat_expr_str n ++ ")  " ++ config_expr_str b
  | multistep'_expr a b p =>
      "STEP' " ++ config_expr_str a ++ "  -->*  " ++ config_expr_str b
  end.

Fixpoint prop0_list_str (l:list prop0_expr) (sep:string) : string :=
  match l with
  | [] => ""
  | [x] => prop0_expr_str x
  | x::t => prop0_expr_str x ++ sep ++ prop0_list_str t sep
  end.

Definition prop_expr_str (x:prop_expr) : string :=
  let '(hyps,concls) := x in
  "    HYP: " ++ prop0_list_str hyps "
    HYP: " ++ "
    CON: " ++ prop0_list_str concls "
    CON: ".

(* ------------------------------------------------------------------ *)
(* Gate (ii): which states do the rule endpoints carry?                *)
(* ------------------------------------------------------------------ *)

Definition cfg_state (c:config_expr) : BBinf.Q :=
  let '(_,_,q,_) := c in q.

Definition prop0_states (x:prop0_expr) : list BBinf.Q :=
  match x with
  | config_eq a b | config_rw a b => [cfg_state a; cfg_state b]
  | multistep_expr a b _ | multistep_lb_expr a b _ => [cfg_state a; cfg_state b]
  | multistep'_expr a b _ => [cfg_state a; cfg_state b]
  | _ => []
  end.

Definition prop_states (x:prop_expr) : list BBinf.Q :=
  let '(hyps,concls) := x in
  flat_map prop0_states hyps ++ flat_map prop0_states concls.

Definition layer_states (x:hlin_layer) : list BBinf.Q :=
  let '((w1_,w0_),(w1,w0),_) := x in
  prop_states (fst w1_) ++ prop_states (fst w0_)
  ++ prop_states (fst w1) ++ prop_states (fst w0).

Fixpoint nodup_N (l:list N) : list N :=
  match l with
  | [] => []
  | x::t => if existsb (N.eqb x) t then nodup_N t else x :: nodup_N t
  end.

Fixpoint states_str (l:list N) : string :=
  match l with
  | [] => ""
  | [x] => N_to_str x
  | x::t => N_to_str x ++ "," ++ states_str t
  end.

(* ------------------------------------------------------------------ *)
(* Gate (iii): which count-language constructors does the proof need?  *)
(*   bit 0 (1)  nat_mul        -- the quadratic family                 *)
(*   bit 1 (2)  nat_powsum     -- the geometric/exponential family     *)
(*   bit 2 (4)  nat_powsum2    -- the level above that                 *)
(*   bit 3 (8)  side_binary*   -- a counter tape representation        *)
(* ------------------------------------------------------------------ *)

Fixpoint ne_flags (x:nat_expr) : N :=
  match x with
  | from_nat _ | nat_var _ | nat_ivar => 0
  | nat_add a b => N.lor (ne_flags a) (ne_flags b)
  | nat_mul a b => N.lor 1 (N.lor (ne_flags a) (ne_flags b))
  | nat_powsum _ n => N.lor 2 (ne_flags n)
  | nat_powsum2 _ n => N.lor 4 (ne_flags n)
  end.

(* which powsum bases appear; k=0 is 2^x, k=1 is 3^x, k=2 is 4^x *)
Fixpoint ne_ks (x:nat_expr) : list N :=
  match x with
  | from_nat _ | nat_var _ | nat_ivar => []
  | nat_add a b | nat_mul a b => ne_ks a ++ ne_ks b
  | nat_powsum k n | nat_powsum2 k n => k :: ne_ks n
  end.

Fixpoint seg_flags (x:seg_expr) : N :=
  match x with
  | seg_nil | seg_sym _ | seg_block _ | seg_var _ => 0
  | seg_concat a b => N.lor (seg_flags a) (seg_flags b)
  | seg_repeat a n => N.lor (seg_flags a) (ne_flags n)
  | seg_arithseq a n =>
      fold_left (fun acc y => N.lor acc (ne_flags (snd y))) a (ne_flags n)
  end.

Fixpoint seg_ks (x:seg_expr) : list N :=
  match x with
  | seg_nil | seg_sym _ | seg_block _ | seg_var _ => []
  | seg_concat a b => seg_ks a ++ seg_ks b
  | seg_repeat a n => seg_ks a ++ ne_ks n
  | seg_arithseq a n => ne_ks n ++ flat_map (fun y => ne_ks (snd y)) a
  end.

Fixpoint side_flags (x:side_expr) : N :=
  match x with
  | side_0inf | side_var _ => 0
  | side_concat a b => N.lor (seg_flags a) (side_flags b)
  | side_binary _ n | side_binary_Pos _ n | side_3ary_Pos _ n | side_BL _ n =>
      N.lor 8 (ne_flags n)
  | side_binary_dec _ len n1 n2 =>
      N.lor 8 (N.lor (ne_flags len) (N.lor (ne_flags n1) (ne_flags n2)))
  end.

Fixpoint side_ks (x:side_expr) : list N :=
  match x with
  | side_0inf | side_var _ => []
  | side_concat a b => seg_ks a ++ side_ks b
  | side_binary _ n | side_binary_Pos _ n | side_3ary_Pos _ n | side_BL _ n => ne_ks n
  | side_binary_dec _ len n1 n2 => ne_ks len ++ ne_ks n1 ++ ne_ks n2
  end.

Definition cfg_flags (c:config_expr) : N :=
  let '(l,r,_,_) := c in N.lor (side_flags l) (side_flags r).

Definition cfg_ks (c:config_expr) : list N :=
  let '(l,r,_,_) := c in side_ks l ++ side_ks r.

Definition prop0_flags (x:prop0_expr) : N :=
  match x with
  | nat_eq a b => N.lor (ne_flags a) (ne_flags b)
  | seg_eq a b | seg_rw a b => N.lor (seg_flags a) (seg_flags b)
  | side_eq a b | side_rw a b => N.lor (side_flags a) (side_flags b)
  | config_eq a b | config_rw a b => N.lor (cfg_flags a) (cfg_flags b)
  | false_prop0 => 0
  | multistep_expr a b n | multistep_lb_expr a b n =>
      N.lor (ne_flags n) (N.lor (cfg_flags a) (cfg_flags b))
  | multistep'_expr a b _ => N.lor (cfg_flags a) (cfg_flags b)
  end.

Definition prop0_ks (x:prop0_expr) : list N :=
  match x with
  | nat_eq a b => ne_ks a ++ ne_ks b
  | seg_eq a b | seg_rw a b => seg_ks a ++ seg_ks b
  | side_eq a b | side_rw a b => side_ks a ++ side_ks b
  | config_eq a b | config_rw a b => cfg_ks a ++ cfg_ks b
  | false_prop0 => []
  | multistep_expr a b n | multistep_lb_expr a b n => ne_ks n ++ cfg_ks a ++ cfg_ks b
  | multistep'_expr a b _ => cfg_ks a ++ cfg_ks b
  end.

Definition prop_flags (x:prop_expr) : N :=
  let '(hyps,concls) := x in
  fold_left (fun acc y => N.lor acc (prop0_flags y)) (hyps ++ concls) 0%N.

Definition prop_ks (x:prop_expr) : list N :=
  let '(hyps,concls) := x in flat_map prop0_ks (hyps ++ concls).

Definition layer_flags (x:hlin_layer) : N :=
  let '((w1_,w0_),(w1,w0),_) := x in
  N.lor (prop_flags (fst w1_))
    (N.lor (prop_flags (fst w0_))
      (N.lor (prop_flags (fst w1)) (prop_flags (fst w0)))).

Definition layer_ks (x:hlin_layer) : list N :=
  let '((w1_,w0_),(w1,w0),_) := x in
  prop_ks (fst w1_) ++ prop_ks (fst w0_) ++ prop_ks (fst w1) ++ prop_ks (fst w0).

(* ------------------------------------------------------------------ *)
(* Reporting                                                           *)
(* ------------------------------------------------------------------ *)

Fixpoint layers_dump (ls:list hlin_layer) (n:nat) : string :=
  match ls with
  | [] => ""
  | x::t =>
      let '((w1_,w0_),(w1,w0),_) := x in
      "  LAYER " ++ N_to_str (N.of_nat n) ++ " w0:
" ++ prop_expr_str (fst w0) ++ "
  LAYER " ++ N_to_str (N.of_nat n) ++ " w1:
" ++ prop_expr_str (fst w1) ++ "
" ++ layers_dump t (Datatypes.S n)
  end.

Definition report (verdict:string) (ls:list hlin_layer) (dump:bool) : string :=
  let sts := nodup_N (flat_map layer_states ls) in
  let fl  := fold_left (fun acc x => N.lor acc (layer_flags x)) ls 0%N in
  let ks  := nodup_N (flat_map layer_ks ls) in
  "RESULT verdict=" ++ verdict
  ++ " nlayers=" ++ N_to_str (N.of_nat (List.length ls))
  ++ " states=" ++ states_str sts
  ++ " nstates=" ++ N_to_str (N.of_nat (List.length sts))
  ++ " flags=" ++ N_to_str fl
  ++ " powsum_k=" ++ states_str ks
  ++ (if dump then "
" ++ layers_dump ls 0 else "").

Definition analyse (tm:TM) (cfg:Config) (T:N) (dump:bool) : unit :=
  match hlin_layers_steps tm cfg T with
  | inr ls =>
      match ls with
      | (_,(w1,w0),_)::_ =>
          let verdict :=
            if check_nonhalt (fst w0) then "nonhalting" else
            match get_halts_at tm (fst w0) with
            | Some (q,s) => "halts"
            | _ => "undecided"
            end in
          pr tt (report verdict ls dump)
      | [] => pr tt (report "undecided-nolayers" ls dump)
      end
  | _ => pr tt "RESULT verdict=timeout nlayers=0 states= nstates=0 flags=0 powsum_k="
  end.

(* ------------------------------------------------------------------ *)
(* The hint interface.                                                  *)
(*                                                                      *)
(* mxdys' counter certs (IndSBCv1.v 106/107, IndBECv1.v 100/122) do NOT *)
(* come from the black-box search: they pass a hand-built [config_SBC]  *)
(* / [config_BEC] carrying [ExtraRules] -- counter increment/decrement  *)
(* rules over (d0,d1,d1a,qL,qR,QL,QR).  That is our anchor family plus   *)
(* lap certificate in his notation.  The stock CLI cannot express one,   *)
(* so the search can only ever be run in its hint-FREE mode, which is    *)
(* not the mode that ate the counter families.  These flags let us feed  *)
(* alphabets we inferred ourselves (alphabet_infer.py) into his engine.  *)
(*                                                                      *)
(* Words are digit strings ("010" = [0;1;0]); "." denotes the empty      *)
(* word.  States are letters ("A" = 0).  NOTE: the search uses these     *)
(* rules WITHOUT proof -- ExtraRules_WF is a separate obligation, so     *)
(* this is an oracle, and every hint it uses must be re-proved.          *)
(* ------------------------------------------------------------------ *)

Fixpoint syms_of_str (x:string) : list BBinf.Sym :=
  match x with
  | EmptyString => []
  | String "."%char _ => []
  | String c x0 => ((N_of_ascii c) - (N_of_ascii "0"%char))%N :: syms_of_str x0
  end.

Definition q_of_str (x:string) : BBinf.Q :=
  match x with
  | String c _ => Q'_from_char c
  | _ => 0%N
  end.

(* Argument parsing: same knobs as [Inductive_inf.parse_args], plus --dump
   and the ExtraRules hints. *)
Fixpoint parse_args2 (ls:list string) (cfg:Config) (tm:option TM) (T:N) (dump:bool) : unit :=
  match ls with
  | "--maxT"::h0::t => parse_args2 t cfg tm (N.of_uint (Decimal_uint_of_str h0)) dump
  | "--max-repeater-len"::h0::t =>
      parse_args2 t (upd_config [set_max_repeater_len (Nat.of_uint (Decimal_uint_of_str h0))] cfg) tm T dump
  | "--max-repeater-size"::h0::t =>
      parse_args2 t (upd_config [set_max_repeater_size (Some (N.of_uint (Decimal_uint_of_str h0)))] cfg) tm T dump
  | "--block-size"::h0::t =>
      let n := Nat.of_uint (Decimal_uint_of_str h0) in
      parse_args2 t (upd_config [
        set_max_repeater_size (Some (N.of_nat n));
        set_max_repeater_len n;
        set_fixed_block_size (Some n)] cfg) tm T dump
  | "--initial-steps"::h0::t =>
      parse_args2 t (upd_config [set_initial_steps (N.of_uint (Decimal_uint_of_str h0))] cfg) tm T dump
  | "--mnc"::h0::t =>
      parse_args2 t (upd_config [set_mnc (N.of_uint (Decimal_uint_of_str h0))] cfg) tm T dump
  | "--max-period"::h0::t =>
      parse_args2 t (upd_config [set_max_period (N.of_uint (Decimal_uint_of_str h0))] cfg) tm T dump
  (* ExtraRules hints, mirroring config_BEC / config_SBC *)
  | "--bec"::d1::qL::qR::QL::QR::t =>
      parse_args2 t (upd_config [add_ex_rules
        [side_binary_inc_rule (syms_of_str d1) (syms_of_str qL) (syms_of_str qR)
                              (q_of_str QL) (q_of_str QR)]] cfg) tm T dump
  | "--becpos"::d0::d1::d1a::qL::qR::QL::QR::t =>
      parse_args2 t (upd_config [add_ex_rules
        [side_binary_Pos_inc_rule (syms_of_str d0) (syms_of_str d1) (syms_of_str d1a)
                                  (syms_of_str qL) (syms_of_str qR)
                                  (q_of_str QL) (q_of_str QR)]] cfg) tm T dump
  | "--dec"::d0::d1::d1a::qL::qR::QL::QR::t =>
      parse_args2 t (upd_config [add_ex_rules
        [side_binary_dec_inc_rule (syms_of_str d0) (syms_of_str d1) (syms_of_str d1a)
                                  (syms_of_str qL) (syms_of_str qR)
                                  (q_of_str QL) (q_of_str QR)]] cfg) tm T dump
  | "--ov0"::d0::d1::d1a::d1b::qL::qR::QL::QR::t =>
      parse_args2 t (upd_config [add_ex_rules
        [side_binary_dec_ov0_rule (syms_of_str d0) (syms_of_str d1) (syms_of_str d1a)
                                  (syms_of_str d1b) (syms_of_str qL) (syms_of_str qR)
                                  (q_of_str QL) (q_of_str QR)]] cfg) tm T dump
  | "--ov1"::d0::d1::d1a::d1b::qL::qR::QL::QR::t =>
      parse_args2 t (upd_config [add_ex_rules
        [side_binary_dec_ov1_rule (syms_of_str d0) (syms_of_str d1) (syms_of_str d1a)
                                  (syms_of_str d1b) (syms_of_str qL) (syms_of_str qR)
                                  (q_of_str QL) (q_of_str QR)]] cfg) tm T dump
  | "--arithseq"::t => parse_args2 t (upd_config [set_enable_arithseq true] cfg) tm T dump
  | "--exploop"::t => parse_args2 t (config_exploop cfg) tm T dump
  | "--dump"::t => parse_args2 t cfg tm T true
  | h::t => parse_args2 t cfg (Some (TM'_from_str (pr h h))) T dump
  | [] =>
      match tm with
      | None => pr tt "usage: dumper [flags] <tm>"
      | Some tm => analyse tm cfg T dump
      end
  end.

Definition exec2 ls := parse_args2 ls default_config None (10^9) false.

Require Import Extraction ExtrOCamlInt63 ExtrOCamlPArray ExtrOcamlNativeString.
Extraction NoInline PArray.array.
Time Extraction "InductiveD" exec2.
