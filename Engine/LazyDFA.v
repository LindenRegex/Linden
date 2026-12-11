From Stdlib Require Import List Lia Bool.
From Stdlib Require Import Relation_Definitions Relation_Operators Operators_Properties.
Import ListNotations.

From Linden Require Import Regex Chars Groups.
From Linden Require Import (* Tree *) Semantics NFA.
From Linden Require Import BooleanSemantics.
From Linden Require Import Parameters (* SeenSets Prefix *).
From Linden Require Import Complexity.
From Warblre Require Import Base RegExpRecord.
From Linden Require Import PikeSubset.
From Linden Require Import PeekingAnalysis.

Section LazyDFA.
  Context {params: LindenParameters}.
  (* Context {VMS: VMSeen}. *)
  Context (rer: RegExpRecord).  
  Context {disj: Disjoint rer}.
  Local Notation compilation' := (@compilation params rer).

(* todo this should probs be in chars *)
Definition next_char (i: input) : option Character :=
  match (next_str i) with
  | c::tail => Some c
  | _ => None
  end.

Definition internal_state: Type := (label * LoopBool). (* "nfa state" *)
Definition internal_state_eq_dec : forall x y : internal_state, {x = y} + {x <> y}.
Proof. repeat (decide equality). Defined.
Definition is_epsilon (c: code) (i: internal_state) : bool :=
  match get_pc c (fst i) with
  | Some (Fork _ _ _) | Some (EndLoop _) | Some (Jmp _) | Some (CheckAnchor _) | Some (BeginLoop) => true 
  | _ => false
  end. 

Definition dfa_state: Type := list internal_state.
Definition dfa_state_eq_dec : forall x y : dfa_state, {x = y} + {x <> y}.
Proof. repeat (decide equality). Defined.

Definition dec_eqb {T} (dec : forall x y : T, {x = y} + {x <> y}) (x y : T) : bool :=
  if dec x y then true else false.

Lemma dec_eqb_true_iff : forall {T} (dec : forall x y : T, {x = y} + {x <> y}) x y,
  dec_eqb dec x y = true <-> x = y.
Proof.
  intros T dec x y. unfold dec_eqb.
  destruct (dec x y); split; intro H; congruence.
Qed.

Lemma dec_eqb_false_iff : forall {T} (dec : forall x y : T, {x = y} + {x <> y}) x y,
  dec_eqb dec x y = false <-> x <> y.
Proof.
  intros T dec x y. unfold dec_eqb.
  destruct (dec x y); split; intro H; congruence.
Qed.

Definition dfa_state_contains (st: dfa_state) (i: internal_state) : bool :=
  List.existsb (fun x => dec_eqb internal_state_eq_dec x i) st.

Theorem dfa_contains_in:
  forall st i,
  dfa_state_contains st i = true <-> In i st.
Proof.
  split; unfold dfa_state_contains; intros;
  destruct (existsb_exists (fun x => dec_eqb internal_state_eq_dec x i) st) as [Hex1 Hex2]; unfold dec_eqb in *.
  - specialize (Hex1 H); destruct Hex1 as [ii[ h1 h2]]; destruct (internal_state_eq_dec ii i); subst; congruence.
  - apply Hex2. exists i; split; destruct (internal_state_eq_dec i i); auto.
Qed.

Definition dfa_state_hasmatch (c:code) (st: dfa_state) : bool :=
  List.existsb (fun '(l, b) => match (get_pc c l) with | Some Accept => true | _ => false end) st.

(* could opti by doing range of bytes instead of having one line in the cache per character... *)
(* current state & char -> next state & found_match *)
Definition transition_table: Type := list (dfa_state * Character * dfa_state * bool). 

(* get next state if cached in table, given current state and what character we're reading *)
Definition get_trans (table: transition_table) (curr: dfa_state) (char: Character) : option (dfa_state * bool) :=
  option_map (fun '(_, _, s', fm) => (s', fm))
  (find (fun '(s, c, _, _) => 
    dec_eqb dfa_state_eq_dec s curr
    && dec_eqb EqDec.eq_dec c char) table).

Lemma empty_trans: 
forall curr char,
  get_trans [] curr char = None.
Proof.
  auto.
Qed.

Definition add_trans (table : transition_table) (curr : dfa_state) (char : Character)
  (next : dfa_state) (found_match : bool) : transition_table :=
    (curr, char, next, found_match) :: table.

Lemma new_tab:
  forall (curr': dfa_state) (char': Character) (next': dfa_state) (b': bool) (ttab ttab': transition_table)
    (NEWTAB: ttab' = add_trans ttab curr' char' next' b')
    (curr next: dfa_state) (char: Character) (b: bool)
    (DIFFTRANS: dec_eqb dfa_state_eq_dec curr' curr = false \/ dec_eqb EqDec.eq_dec char' char = false),
      get_trans ttab curr char = get_trans ttab' curr char.
Proof.
  intros. subst ttab'.
  unfold get_trans, add_trans.
  cbn [find].
  destruct DIFFTRANS as [H | H].
  - rewrite H. cbn [andb]. reflexivity.
  - rewrite H. rewrite Bool.andb_false_r. reflexivity.
Qed.

Lemma get_trans_add_trans_gen_inv :
  forall (ttab : transition_table) (curr curr0 next next0 : dfa_state) 
         (char char0 : Character) (fm b : bool),
    get_trans (add_trans ttab curr char next fm) curr0 char0 = Some (next0, b) ->
    (curr = curr0 /\ char = char0 /\ next = next0 /\ fm = b) \/
    (get_trans ttab curr0 char0 = Some (next0, b)).
Proof.
  intros ttab curr curr0 next next0 char char0 fm b H.
  unfold get_trans, add_trans in H.
  simpl in H.
  destruct (dec_eqb dfa_state_eq_dec curr curr0) eqn:Hcurr;
  destruct (dec_eqb EqDec.eq_dec char char0) eqn:Hchar;
  simpl in H.
  - left.
    apply dec_eqb_true_iff in Hcurr.
    apply dec_eqb_true_iff in Hchar.
    injection H as Hnext Hb.
    auto.
  - right. exact H.
  - right. exact H.
  - right. exact H.
Qed.


(* states of the LazyDFA algorithm *)
Inductive ldfa_state : Type :=
| LDFA (curr: dfa_state) (inp: input) (ttab: transition_table) (best: option input) (*next: dfa_state*)
| LDFA_final (res:option input). (* seulement à la toute fin de la main loop *)
(* assuming that we have an anchored search, we just need to report the input, since we have no capture group *)


(********** epsilon-exploration **********)

Inductive ldfa_epsilon_state : Type :=
| LDFA_Eps_Running (inp: input) (out: dfa_state) (workqueue: dfa_state)
| LDFA_Eps_Done (out: dfa_state).

Definition is_epsilon_break (c:code) (curr: internal_state) : bool :=
match get_pc c (fst curr) with
| None | Some (Consume _) | Some (KillThread) | Some (Accept) => true
| _ => false
end.

Definition is_epsilon_skip (c:code) (curr:internal_state) : bool :=
match get_pc c (fst curr) with
| Some (SetRegOpen _) | Some (SetRegClose _) | Some (ResetRegs _) => true
| _ => false
end.

Definition next_step (curr:internal_state) : internal_state := (fst curr + 1, snd curr).

(*
  Return the list (ordered by priority) of nfa states (constituant un dfa_state) reachable through epsilon transitions (without consuming input)
  from given nfa_start_state (with its boolean for nullable quantifier), and given the input to check the anchors
  attention ! on doit passer out, parce que le set est partagé entre les states du ldfa 
  equiv to epsilon_closure_single, de base c'est appelé avec une workqueue contenant que 1 nfa_state 
*)
Inductive epsilon_loop_rel (c: code): ldfa_epsilon_state -> ldfa_epsilon_state -> Prop :=
| elr_final : forall inp out, (* return out when workqueue empty *)
  epsilon_loop_rel c (LDFA_Eps_Running inp out []) (LDFA_Eps_Done out) 
| elr_seen : (* if curr is already in out, we skip it and work on the rest of the workqueue *)
  forall inp out curr tail 
  (SEEN: dfa_state_contains out curr = true),
    epsilon_loop_rel c (LDFA_Eps_Running inp out (curr :: tail)) (LDFA_Eps_Running inp out (tail))
| elr_break : (* break : we go back to the workqueue pop after inserting curr at the end *)
  forall inp out (curr: internal_state) (tail: dfa_state) 
  (NOTSEEN: dfa_state_contains out curr = false) 
  (BREAK_PCS: is_epsilon_break c curr = true),
    epsilon_loop_rel c (LDFA_Eps_Running inp out (curr :: tail)) (LDFA_Eps_Running inp (out ++ [curr]) (tail))
| elr_fork : (* we insert current in out, and head of workqueue is direct followup, but we also add the future explo at the tail *)
  forall inp out curr tail out1 out2 p
  (NOTSEEN: dfa_state_contains out curr = false) 
  (FORK_PC: get_pc c (fst curr) = Some (Fork p out1 out2)),
    epsilon_loop_rel c 	(LDFA_Eps_Running inp out (curr :: tail)) 
                        (LDFA_Eps_Running inp (out ++ [curr]) ((out1, snd curr) :: [(out2, snd curr)] ++ tail))
| elr_jmp : (* jump : we go to the indicated label *)
  forall inp out curr tail l 
  (NOTSEEN: dfa_state_contains out curr = false) 
  (JMP_PC: get_pc c (fst curr) = Some (Jmp l)),
    epsilon_loop_rel c (LDFA_Eps_Running inp out (curr :: tail)) (LDFA_Eps_Running inp (out ++ [curr]) ((l, snd curr) :: tail))
| elr_anc_unsat : (* not satisfied anchor : the current thread dies *)
  forall inp out curr tail anc 
  (NOTSEEN: dfa_state_contains out curr = false)
  (ANC_PC: get_pc c (fst curr) = Some (CheckAnchor anc))
  (ANC_UNSAT: anchor_satisfied rer anc inp = false),
    epsilon_loop_rel c (LDFA_Eps_Running inp out (curr :: tail)) (LDFA_Eps_Running inp (out ++ [curr]) (tail))
| elr_anc_sat : (* satisfied anchor : we continue to the next pc *)
  forall inp out curr tail anc 
  (NOTSEEN: dfa_state_contains out curr = false)
  (ANC_PC: get_pc c (fst curr) = Some (CheckAnchor anc))
  (ANC_SAT: anchor_satisfied rer anc inp = true),
    epsilon_loop_rel c 	(LDFA_Eps_Running inp out (curr :: tail)) 
                        (LDFA_Eps_Running inp (out ++ [curr]) ((next_step curr) :: tail))
| elr_bgnloop : (* beginloop : we continue to next pc and set loop bool *)
  forall inp out curr tail 
  (NOTSEEN: dfa_state_contains out curr = false) 
  (BGNLOOP_PC: get_pc c (fst curr) = Some (BeginLoop)),
    epsilon_loop_rel c  (LDFA_Eps_Running inp out (curr :: tail)) 
                        (LDFA_Eps_Running inp (out ++ [curr]) ((fst curr + 1, CannotExit) :: tail))
| elr_endloop_sat : (* end_loop which can exit : we continue to next label *)
  forall inp out curr tail l 
  (NOTSEEN: dfa_state_contains out curr = false)
  (ENDLOOP_PC: get_pc c (fst curr) = Some (EndLoop l))
  (ENDLOOP_EXIT: (snd curr) = CanExit),
    epsilon_loop_rel c (LDFA_Eps_Running inp out (curr :: tail)) (LDFA_Eps_Running inp (out ++ [curr]) ((l, CanExit) :: tail))
| elr_endloop_unsat : (* end_loop which cannot exit : the current thread dies, we break *)
  forall inp out curr tail l 
  (NOTSEEN: dfa_state_contains out curr = false)
  (ENDLOOP_PC: get_pc c (fst curr) = Some (EndLoop l))
  (ENDLOOP_BLOCKED: (snd curr) = CannotExit),
    epsilon_loop_rel c (LDFA_Eps_Running inp out (curr :: tail)) (LDFA_Eps_Running inp (out ++ [curr]) (tail))
| elr_reg_skip : (* we consider capture groups operations as nop and simply skip them *)
  forall inp out (curr: internal_state) (tail: dfa_state) 
  (NOTSEEN: dfa_state_contains out curr = false) 
  (SKIP_PCS: is_epsilon_skip c curr = true),
    epsilon_loop_rel c (LDFA_Eps_Running inp out (curr :: tail)) (LDFA_Eps_Running inp (out ++ [curr]) ((next_step curr) :: tail)).


(********** compute next nfa states **********)


Inductive ldfa_nextloop_state : Type :=
| LDFA_Next_Running (next: dfa_state) (current_pcs: dfa_state)
| LDFA_Next_Done (next: dfa_state) (found_match: bool).

Definition is_nextloop_skip (c:code) (curr:internal_state) : bool :=
match get_pc c (fst curr) with
| Some (Consume _) | Some Accept | Some KillThread => false
| _ => true
end.

Inductive next_loop_rel (c:code) (i:input) : ldfa_nextloop_state -> ldfa_nextloop_state -> Prop :=
| nlr_final : forall n,
  next_loop_rel c i (LDFA_Next_Running n []) (LDFA_Next_Done n false)
| nlr_accept : forall n pc pcs
  (ACCEPT_PC: get_pc c (fst pc) = Some (Accept)),
    next_loop_rel c i (LDFA_Next_Running n (pc :: pcs)) (LDFA_Next_Done n true)
| nlr_consume : forall n pc pcs cd out
  (CONSUME_PC: get_pc c (fst pc) = Some (Consume cd))
  (CAN_READ_CHAR: check_read rer cd i forward = CanRead)
  (* have to pass current n as the "out" since it's shared between current threads *)
  (EPSI: clos_refl_trans _ (epsilon_loop_rel c) (LDFA_Eps_Running i n ([(fst pc + 1, CanExit)])) (LDFA_Eps_Done out)),
    next_loop_rel c i (LDFA_Next_Running n (pc :: pcs)) (LDFA_Next_Running (out) pcs)
| nlr_noconsume : forall n pc pcs cd (* if we can't read, we skip *)
  (CONSUME_PC: get_pc c (fst pc) = Some (Consume cd))
  (CANT_READ_CHAR: check_read rer cd i forward = CannotRead),
    next_loop_rel c i (LDFA_Next_Running n (pc :: pcs)) (LDFA_Next_Running n pcs)
| nlr_skip : forall n pc pcs
  (SKIP_PCS: is_nextloop_skip c pc = true),
    next_loop_rel c i (LDFA_Next_Running n (pc :: pcs)) (LDFA_Next_Running n pcs)
| nlr_kill : forall n pc pcs
  (KILL_PC: get_pc c (fst pc) = Some (KillThread)),
    next_loop_rel c i (LDFA_Next_Running n (pc :: pcs)) (LDFA_Next_Done [] false).


(********** main loop **********)

(* 
| LDFA (curr: dfa_state) (inp: input) (ttab: transition_table) (best: option input)
| LDFA_final (res:option input). 
assuming init_state : LDFA (curr = (epsilon_closure c i [] code@0)) (i) (ttab = []) (best = None)
assuming infinite cache for now : could late add non deterministic step that clears the cache
*)
Inductive ldfa_loop_rel (c:code) : ldfa_state -> ldfa_state -> Prop := 
| ldfalr_final_match : forall i curr ttab best
  (* if we're at the end of the input, we check if there was a match at the last char then return the best match *)
  (EOI: advance_input i forward = None)
  (HAS_MATCH: dfa_state_hasmatch c curr = true),
    ldfa_loop_rel c (LDFA curr i ttab best) (LDFA_final (Some i))
| ldfalr_final_nomatch : forall i curr ttab best
  (* if we're at the end of the input, we check if there was a match at the last char then return the best match *)
  (EOI: advance_input i forward = None)
  (NO_MATCH: dfa_state_hasmatch c curr = false),			
    ldfa_loop_rel c (LDFA curr i ttab best) (LDFA_final best)
| ldfalr_cached_match : forall curr i ttab best next next_i char (* if next state is cached and contains a match *)
  (NEXT_CHAR: next_char i = Some char)
  (CACHED_TRANS: get_trans ttab curr char = Some (next, true))
  (ADVANCE: advance_input i forward = Some next_i),
    ldfa_loop_rel c (LDFA curr i ttab best) (LDFA next next_i ttab (Some i)) (* update curr, inp, best *)
| ldfalr_cached_nomatch : forall curr i ttab best next next_i char (* if next state is cached and doesn't have a match *)
  (NEXT_CHAR: next_char i = Some char)
  (CACHED_TRANS: get_trans ttab curr char = Some (next, false))
  (ADVANCE: advance_input i forward = Some next_i),
    ldfa_loop_rel c (LDFA curr i ttab best) (LDFA next next_i ttab best) (* update curr, inp *)
| ldfalr_new_match : forall curr i ttab best next next_i char (* if next state isn't cached, we calc it and it has match *)
  (NEXT_CHAR: next_char i = Some char)
  (NOT_CACHED_TRANS: get_trans ttab curr char = None)
  (ADVANCE: advance_input i forward = Some next_i)
  (COMP_NEXT: clos_refl_trans _ (next_loop_rel c i) (LDFA_Next_Running [] curr) (LDFA_Next_Done next true)),
    let next_ttab := (add_trans ttab curr char next true) in
    ldfa_loop_rel c (LDFA curr i ttab best) (LDFA next next_i next_ttab (Some i)) (* update curr, inp, best, table *)
| ldfalr_new_nomatch : forall curr i ttab best next next_i char (* if next state isn't cached, we calc it and doesn't match *)
  (NEXT_CHAR: next_char i = Some char)
  (NOT_CACHED_TRANS: get_trans ttab curr char = None)
  (ADVANCE: advance_input i forward = Some next_i)
  (COMP_NEXT: clos_refl_trans _ (next_loop_rel c i) (LDFA_Next_Running [] curr) (LDFA_Next_Done next false)),
    let next_ttab := (add_trans ttab curr char next false) in
    ldfa_loop_rel c (LDFA curr i ttab best) (LDFA next next_i next_ttab best) (* update curr, inp, table *)
.


(********** initial state **********)

Definition initial_int_state : internal_state := (0, CanExit).
Definition initial_epsilon_state (inp: input) : ldfa_epsilon_state := LDFA_Eps_Running inp [] [initial_int_state].

Definition epsilon_closure_rel (c : code) (start : internal_state) (inp : input) (out : dfa_state) : Prop :=
  clos_refl_trans _ (epsilon_loop_rel c) (LDFA_Eps_Running inp [] [start]) (LDFA_Eps_Done out).

(* tells if given "st" state is an initial ldfa state *)
Definition initial_ldfa_rel (c : code) (inp : input) (st : ldfa_state) : Prop :=
  exists initial_dfa_state, 
    epsilon_closure_rel c initial_int_state inp initial_dfa_state 
    /\ st = LDFA initial_dfa_state inp [] None.


(********** determinism of the relations **********)

(* The epsilon step relation is deterministic *)
Theorem ldfa_epsilon_deterministic:
  forall c epso eps1 eps2
  (STEP1: epsilon_loop_rel c epso eps1)
  (STEP2: epsilon_loop_rel c epso eps2),
    eps1 = eps2.
Proof.
  intros. 
  inversion STEP1 ; subst; inversion STEP2; subst;
  unfold is_epsilon_break, is_epsilon_skip in *;
  repeat match goal with
  | H : get_pc ?c ?l = Some _ |- _ =>  rewrite H in *
  | H : context [match get_pc ?c ?l with _ => _ end] |- _ =>
    destruct (get_pc c l) as [ instr | ]; [ destruct instr | ]
    end; try discriminate; try congruence.		  
Qed.

(* a done state can't eps-step to anything *)
Lemma eps_done_terminal : forall c out s,
  ~ epsilon_loop_rel c (LDFA_Eps_Done out) s.
Proof. intros c out s H. inversion H. Qed.

(* a done state can only eps-star to itself *)
Lemma rtc_eps_done : forall c out next,
  clos_refl_trans _ (epsilon_loop_rel c) (LDFA_Eps_Done out) next ->
    next = LDFA_Eps_Done out.
Proof.
  intros.
  remember (LDFA_Eps_Done out) as out_state.
  induction (H); subst; auto.
  - pose proof (eps_done_terminal _ _ _ H0) as Hdone. contradiction.
  - specialize (IHc0_1 eq_refl c0_1); subst;
  apply IHc0_2; auto.
Qed.

(*  
    x -> y & x -*> b means 
    either x->y was the first (deter) step towards b and thus we can continue y-*>b 
    or it already is b
*)
Lemma rtc_eps_step : forall c x y b,
  epsilon_loop_rel c x y ->
  clos_refl_trans _ (epsilon_loop_rel c) x b ->
    clos_refl_trans _ (epsilon_loop_rel c) y b \/ b = x.
Proof.
  intros c x y b H_step H.
  revert y H_step.
  induction H as [x b Hb | | x m b H1 IH1 H2 IH2]; intros y H_step; auto.
  - (* x -> b, and x -> y, so y = b & b -*> b *)
    assert (y = b) by (eapply ldfa_epsilon_deterministic; eauto).
    subst. left. apply rt_refl.
  - (* x -*> m -*> b *)
    destruct (IH1 _ H_step) as [Hym | Hmx].
    + (* y -*> m -*> b *) left. eapply rt_trans; eauto.
    + subst. apply IH2. exact H_step.
Qed.

Lemma rtc_eps_to_done : forall c start mid o
  (STARsm: clos_refl_trans _ (epsilon_loop_rel c) start mid)
  (STARsd: clos_refl_trans _ (epsilon_loop_rel c) start (LDFA_Eps_Done o)),
    clos_refl_trans _ (epsilon_loop_rel c) mid (LDFA_Eps_Done o).
Proof.
  intros.
  induction STARsm; intros; auto.
  - destruct (rtc_eps_step _ _ _ _ H STARsd); auto.
    subst. exfalso. eapply eps_done_terminal; eauto.
Qed.

Lemma epsilon_rtc_deterministic : 
  forall c s out1 out2
  (CLOS1: clos_refl_trans _ (epsilon_loop_rel c) s (LDFA_Eps_Done out1)) 
  (CLOS2: clos_refl_trans _ (epsilon_loop_rel c) s (LDFA_Eps_Done out2)),
    out1 = out2.
Proof.
  intros.
  remember (LDFA_Eps_Done out1) as end1 eqn:Hend1.
  remember (LDFA_Eps_Done out2) as end2 eqn:Hend2.
  revert out1 Hend1.
  induction (CLOS1) as [ | | start mid fin STEP1 IH1 STEP2 IH2]; intros; subst.
  - inversion CLOS2; subst.
      + assert (LDFA_Eps_Done out1 = LDFA_Eps_Done out2).
      eapply (ldfa_epsilon_deterministic c x _ _ H H0). 
      congruence.
      + pose proof (eps_done_terminal _ _ _ H) as Hdone. contradiction.
      + destruct (rtc_eps_step _ _ _ _ H CLOS2) as [Hd | Hx].
      * apply rtc_eps_done in Hd; congruence.
      * subst. exfalso. eapply eps_done_terminal; eauto.
  - pose proof (rtc_eps_done _ _ _ CLOS2 ). congruence.
  - specialize (IH1 STEP1 CLOS2 ) ; specialize (IH2 STEP2).
  (* can prove [mid = Done out1] or [mid -*> Done out2]
      mid could be step(s) before Done out1, so no?
  *)
  pose proof (rtc_eps_to_done _ _ _ _ STEP1 CLOS2) as Hmid.
  eapply (IH2 Hmid out1 eq_refl). 
Qed.

Theorem ldfa_next_deterministic:
  forall c i nexto next1 next2
  (STEP1: next_loop_rel c i nexto next1)
  (STEP2: next_loop_rel c i nexto next2),
    next1 = next2.
Proof.
  intros.
  inversion STEP1 ; subst; inversion STEP2; try reflexivity; unfold is_nextloop_skip in *;
  repeat match goal with
  | H : get_pc ?c ?l = Some _ |- _ =>  rewrite H in *
  end; try congruence; subst.
  assert (out = out0) by (eapply epsilon_rtc_deterministic; eauto).
  congruence.
Qed.

(****************)

(* a done state can't next-step to anything *)
Lemma next_done_terminal : forall c i out b s,
  ~ next_loop_rel c i (LDFA_Next_Done out b) s.
Proof. intros until 1. inversion H. Qed.

(* a done state can only next-star to itself *)
Lemma rtc_next_done : forall c i out b next,
  clos_refl_trans _ (next_loop_rel c i) (LDFA_Next_Done out b) next ->
    next = LDFA_Next_Done out b.
Proof.
  intros.
  remember (LDFA_Next_Done out b) as out_state.
  induction (H); subst; auto.
  - pose proof (next_done_terminal _ _ _ _ _ H0) as Hdone. contradiction.
  - specialize (IHc0_1 eq_refl c0_1); subst.
  apply IHc0_2; auto.
Qed.

(* 
  x -> y & x -*> b means 
  either x->y was the first (deter) step towards b and thus we can continue y-*>b 
  or it already is b
*)
Lemma rtc_next_step : forall c i x y b,
  next_loop_rel c i x y ->
  clos_refl_trans _ (next_loop_rel c i) x b ->
    clos_refl_trans _ (next_loop_rel c i) y b \/ b = x.
Proof.
  intros c i x y b H_step H.
  revert y H_step.
  induction H as [x b Hb | | x m b H1 IH1 H2 IH2]; intros y H_step; auto.
  - assert (y = b) by (eapply ldfa_next_deterministic; eauto).
    subst. left. apply rt_refl.
  - destruct (IH1 _ H_step) as [Hym | Hmx].
    + left. eapply rt_trans; eauto.
    + subst. apply IH2. exact H_step.
Qed.

Lemma rtc_next_to_done : forall c i start mid o b
  (STARsm: clos_refl_trans _ (next_loop_rel c i) start mid)
  (STARsd: clos_refl_trans _ (next_loop_rel c i) start (LDFA_Next_Done o b)),
    clos_refl_trans _ (next_loop_rel c i) mid (LDFA_Next_Done o b).
Proof.
  intros.
  induction STARsm; intros; auto.
  destruct (rtc_next_step _ _ _ _ _ H STARsd).
  + exact H0.
  + subst. exfalso. eapply next_done_terminal; eauto.
Qed.

Lemma next_rtc_deterministic : 
  forall c i s out1 b1 out2 b2
  (CLOS1: clos_refl_trans _ (next_loop_rel c i) s (LDFA_Next_Done out1 b1)) 
  (CLOS2: clos_refl_trans _ (next_loop_rel c i) s (LDFA_Next_Done out2 b2)),
    out1 = out2 /\ b1 = b2.
Proof.
  intros.
  remember (LDFA_Next_Done out1 b1) as end1 eqn:Hend1.
  remember (LDFA_Next_Done out2 b2) as end2 eqn:Hend2.
  revert out1 b1 Hend1 (* out2 Hend2 *).
  induction (CLOS1) as [ | | start mid fin STEP1 IH1 STEP2 IH2]; intros; subst.
  - inversion CLOS2; subst.
    + assert (LDFA_Next_Done out1 b1 = LDFA_Next_Done out2 b2).
    eapply (ldfa_next_deterministic c i x _ _ H H0). constructor; congruence.
    + pose proof (next_done_terminal _ _ _ _ _ H) as Hdone. contradiction.
    + destruct (rtc_next_step _ _ _ _ _ H CLOS2) as [Hd | Hx].
    * apply rtc_next_done in Hd; constructor; congruence.
    * subst. exfalso. eapply next_done_terminal; eauto.
  - pose proof (rtc_next_done _ _ _ _ _ CLOS2 ). constructor; congruence.
  - specialize (IH1 STEP1 CLOS2 ) ; specialize (IH2 STEP2).
  pose proof (rtc_next_to_done _ _ _ _ _ _ STEP1 CLOS2) as Hmid.
  constructor;
  eapply (IH2 Hmid out1 _ eq_refl). 
Qed.

(* todo bouger dans chars aussi? *)
Theorem next_char_deterministic:
  forall i char1 char2
  (NC1: next_char i = Some char1)
  (NC2: next_char i = Some char2),
    char1 = char2.
Proof.
  intros. unfold next_char, next_str in *.
  congruence.
Qed.

Theorem ldfa_deterministic:
  forall c ldfao ldfa1 ldfa2
  (STEP1: ldfa_loop_rel c ldfao ldfa1)
  (STEP2: ldfa_loop_rel c ldfao ldfa2),
    ldfa1 = ldfa2.
Proof.
  intros.
  inversion STEP1 ; subst; inversion STEP2; subst; try reflexivity;
  repeat match goal with
  | H : advance_input ?i ?forward = _ |- _ => rewrite H in *
  | H : dfa_state_hasmatch ?c ?curr = _ |- _ => rewrite H in *
  end; try congruence; inversion ADVANCE; 
  destruct (next_rtc_deterministic _ _ _ _ _ _ _ COMP_NEXT COMP_NEXT0) as [NEXT_DETER_O NEXT_DETER_B]; 
  subst; try congruence; unfold add_trans in *; 
  epose proof (next_char_deterministic _ _ _ NEXT_CHAR NEXT_CHAR0 ); subst; reflexivity.
Qed.


(********** progress of the relations **********)

Lemma steps_crt:
  forall A (R:A->A->Prop) (x y:A) n,
    steps R x n y -> clos_refl_trans _ R x y.
Proof.
  intros A R x y n H.
  induction H as [a n | x y z n STEP TRC IH].
  - apply rt_refl.
  - eapply rt_trans.
    + apply rt_step. exact STEP.
    + exact IH.
Qed.

Lemma steps_app:
  forall A (R:A->A->Prop) (x y z:A) n1 n2,
    steps R x n1 y -> steps R y n2 z -> exists n, steps R x n z.
Proof.
  intros A R x y z n1 n2 H1.
  induction H1 as [a n | x' y' z' n STEP TRC IH]; intros H2.
  - eexists. exact H2.
  - destruct (IH H2) as [m Hm].
    exists (S m). eapply steps_cons; eauto.
Qed.

Lemma crt_steps:
  forall A (R:A->A->Prop) (x y:A),
    clos_refl_trans _ R x y -> exists n, steps R x n y.
Proof.
  intros A R x y H.
  induction H as [x y Hxy | x | x y z H1 IH1 H2 IH2].
  - exists 1. eapply steps_cons; [exact Hxy | apply steps_refl].
  - exists 0. apply steps_refl.
  - destruct IH1 as [n1 S1], IH2 as [n2 S2].
    destruct (steps_app _ _ _ _ _ _ _ S1 S2) as [n S].
    exists n. exact S.
Qed.

Theorem ldfa_eps_progress:
  forall c inp out wq,
  exists eps_next,
    epsilon_loop_rel c (LDFA_Eps_Running inp out wq) eps_next.
Proof.
  intros.
  destruct wq as [| curr wq].
  - eexists. apply elr_final.
  - destruct (dfa_state_contains out curr) eqn:SEEN.
    + eexists. apply elr_seen. eauto.
    + destruct (get_pc c (fst curr)) eqn:CURR_PC.
      * destruct b;
      try solve [eexists; eapply elr_break; eauto; unfold is_epsilon_break; rewrite CURR_PC; reflexivity];
      try solve [eexists; eapply elr_reg_skip; eauto; unfold is_epsilon_skip; rewrite CURR_PC; reflexivity]. 
      -- destruct (anchor_satisfied rer a inp) eqn:SAT_ANC; eexists; [eapply elr_anc_sat | eapply elr_anc_unsat]; eauto.
      -- eexists; apply elr_jmp; eauto.
      -- eexists; eapply elr_fork; eauto.
      -- eexists; apply elr_bgnloop; eauto.
      -- destruct (snd curr) eqn:EXIT; eexists; [apply elr_endloop_sat | eapply elr_endloop_unsat]; eauto.			
      * eexists. apply elr_break. eauto. unfold is_epsilon_break. rewrite CURR_PC. reflexivity.
Qed.

(******* EPSILON TERMINATION & PROGRESS ********)

Definition eps_measure (c:code) (st: ldfa_epsilon_state): nat :=
  match st with
  | LDFA_Eps_Done out => 0
  | LDFA_Eps_Running inp out wq => 1 + length wq + 2 * (2 * length c - length out)
  end.

(* every label is in the code, "valid" *)
Definition in_range (c:code) (st: dfa_state) : Prop :=
  List.Forall (fun '(l, b) => l < length c) st.

Definition get_out (st: ldfa_epsilon_state): dfa_state :=
  match st with
  | LDFA_Eps_Done out => out
  | LDFA_Eps_Running inp out wq => out
  end.

Definition get_wq (st: ldfa_epsilon_state): dfa_state :=
  match st with
  | LDFA_Eps_Done out => []
  | LDFA_Eps_Running inp out wq => wq
  end.

(* The invariant that is preserved through epsilon steps, with a measure that strictly decreases *)
Inductive ldfa_eps_inv (c:code): ldfa_epsilon_state -> nat -> Prop :=
| eps_inv: forall st
  (* (OUTBOUND: length (get_out st) <= 2 * length (c)) // découle de wf *)
  (NODUP: NoDup (get_out st))
  (WFOUT: in_range c (get_out st))
  (WFWQ: in_range c (get_wq st)),
  ldfa_eps_inv c st (eps_measure c st).

(* on sait que forall out in Eps_Running states, out <= 2x codesize 
parce que c'est des distinct states équiv à "seen" 
wf_size dit la même
*)

(* 
peut etre faudrait une def de "valid state" càd un state atteignable -> wellformed??????

comme ça on peut prouver que tt eps_stt atteignables a un out sans dupli

en fait on sait que "2*codesize - |out|" c'est pas = 0 parce que out contient pas curr, donc forcément il reste des free spots 
*)

Ltac simpl_length := 
  match goal with
  | H: _ |- context[length (_ ++ _)] => rewrite length_app
  | H: _ |- context[length (_ :: _)] => rewrite length_cons
  | H: _ |- context[_ + 0] => rewrite PeanoNat.Nat.add_0_r
  | H: context[_ + 0] |- _ => rewrite PeanoNat.Nat.add_0_r in H
  | H: _ |- S _ < S _ => rewrite <- PeanoNat.Nat.succ_lt_mono 
  | H: _ |- NoDup [] => constructor
  | _ => unfold in_range; simpl in *; auto; try lia
  end.

Ltac solver :=
  match goal with
  | H: Forall ?P (?a :: ?l) |- Forall ?p ?l => eapply Forall_inv_tail; eauto
  | H: NoDup ?out |- NoDup (?out ++ ?curr) => apply NoDup_app; auto; [constructor; auto; constructor | ]
  | HIN: In ?a ?out, NOTSEEN: dfa_state_contains ?out ?a = false |- _ 
    => destruct (dfa_contains_in out a) as [hin1 hin2]; specialize (hin2 HIN); congruence
  | H: _ \/ _ |- _ => destruct H
  | WFWQ: Forall ?P (?curr :: ?tail) |- Forall ?P (?out ++ [?curr]) 
    => apply Forall_app; split; auto; apply Forall_cons; auto; eapply (Forall_inv WFWQ)
  | H: _ |- Forall _ (_ :: _) => constructor
  | WFCODE : forall (pc : label) (i : bytecode) (next : label),
    get_pc ?c pc = Some i -> In next (next_pcs pc i) -> next < size ?code |- _ < length ?code 
    => eapply WFCODE
  | H: _ |- S (fst ?curr) = fst ?curr + 1 \/ _ => left; lia
  | H: _ |- NoDup [] => constructor
  | H: NoDup (?pc :: ?pcs) |- NoDup ?pcs => pose proof (NoDup_cons_iff pc pcs) as [H1 H2]; apply H1; auto
  | _ => unfold not; intros; subst; simpl in *; eauto
  end.

Lemma out_small:
  forall code dfa_st l b 
  (WFOUT: in_range code dfa_st) 
  (INOUT: In (l, b) dfa_st), 
    l < length code.
Proof.
  intros. unfold in_range in *.
  rewrite Forall_forall in WFOUT.
  specialize (WFOUT (l, b) INOUT). auto.
Qed.

Theorem out_size:
  forall code dfa_st
  (NODUP: NoDup dfa_st)
  (WFOUT: in_range code dfa_st),
    length dfa_st <= 2 * length code.
Proof.
  intros. rewrite <- possible_size.
  apply NoDup_incl_length; auto.
  unfold incl in *; intros [l b] HIN.
  pose proof (out_small _ _ _ _ WFOUT HIN).
  apply possible_all; auto.
Qed.

(* somehow i'm not using this lemma??? *)
Lemma eps_step_wf:
  forall code inp out1 out2 curr tail new_wq new_st i
  (STEP: epsilon_loop_rel code (LDFA_Eps_Running inp out1 (curr :: tail)) (LDFA_Eps_Running inp out2 (new_wq ++ tail)))
  (GET: get_pc code (fst curr) = Some i)
  (NOTSEEN: dfa_state_contains out1 curr = false),
    In new_st new_wq ->
      In (fst new_st) (next_pcs (fst curr) i).
Proof.
  intros.
  inversion STEP; subst; [congruence | ..]; unfold is_epsilon_break, is_epsilon_skip, next_pcs in *.
  - assert (new_wq = []) by 
  (apply (app_inv_tail tail); auto). 
  subst; inversion H.
  - assert (new_wq = [(out0, snd curr); (out3, snd curr)]) by 
  (apply (app_inv_tail tail); auto). 
  assert (i = (Fork p out0 out3)) by congruence.
  subst; inversion H ; [| inversion H0]; subst; simpl; auto.
  - assert (new_wq = [(l, snd curr)]) by 
  (apply (app_inv_tail tail); auto). 
  assert (i = (Jmp l)) by congruence.
  subst; inversion H; [| inversion H0]; subst; simpl; auto.
  - assert (new_wq = []) by 
  (apply (app_inv_tail tail); auto). 
  assert (i = (CheckAnchor anc)) by congruence.
  subst; inversion H.
  - assert (new_wq = [next_step curr]) by 
  (apply (app_inv_tail tail); auto). 
  assert (i = (CheckAnchor anc)) by congruence.
  unfold next_step in *; subst; inversion H; subst; simpl; auto; lia.
  - assert (new_wq = [(fst curr + 1, CannotExit)]) by 
  (apply (app_inv_tail tail); auto). 
  assert (i = (BeginLoop)) by congruence.
  subst; inversion H; subst; simpl; auto; lia.
  - assert (new_wq = [(l, CanExit)]) by 
  (apply (app_inv_tail tail); auto). 
  assert (i = (EndLoop l)) by congruence.
  subst; inversion H; subst; simpl; auto; lia.
  - assert (new_wq = []) by 
  (apply (app_inv_tail tail); auto). 
  assert (i = (EndLoop l)) by congruence.
  subst; inversion H.  
  - assert (new_wq = [next_step curr]) by 
  (apply (app_inv_tail tail); auto). 
  destruct (get_pc code (fst curr)); [destruct b|]; try congruence; inversion GET;
  subst; inversion H; unfold next_step in *; simpl; auto; rewrite <- H0; simpl; lia. 
Qed.

Lemma full_out: forall (code: NFA.code) out (curr: internal_state)
  (WFOUT : Forall (fun '(l, _) => l < length code) out)
  (FULLOUT : length out = length (possible_elements (length code)))
  (NODUP : NoDup out)
  (WFCURR : fst curr < length code),
    dfa_state_contains out curr = true.
Proof.
  unfold size; intros.
  destruct (dfa_contains_in out curr) as [hin1 hin2].
  destruct (dfa_state_contains out curr) eqn:H; [reflexivity |].
  exfalso.
  assert (NIN : ~ In curr out).
  { intro HIN. specialize (hin2 HIN). congruence. }
  assert (LEN : length (curr :: out) <= length (possible_elements (length code))).
  { apply NoDup_incl_length.
    - constructor; assumption.
    - intros [l b] IN. destruct IN as [EQ | IN].
      + subst curr. apply possible_all. exact WFCURR.
      + rewrite Forall_forall in WFOUT.
        specialize (WFOUT _ IN). simpl in WFOUT.
        apply possible_all. exact WFOUT. }
  simpl in LEN. rewrite <- FULLOUT in LEN.
  eapply PeanoNat.Nat.nle_succ_diag_l; eauto.
Qed.

Theorem ldfa_eps_decreases:
  forall code s1 s2 m1,
    code_wf code (size code) ->
    (* nonempty code -> *)
    epsilon_loop_rel code s1 s2 ->
    ldfa_eps_inv code s1 m1 ->
    exists m2, ldfa_eps_inv code s2 m2 /\ m2 < m1.
Proof.
  intros code s1 s2 m1 WFCODE STEP INV1.
  inversion STEP; inversion INV1; 
  exists (eps_measure code s2); subst; 
  pose proof (out_size _ _ NODUP WFOUT) as OUTBOUND; 
  unfold eps_measure, in_range, get_wq, get_out, code_wf, is_epsilon_skip in *
  ; [ .. | destruct (get_pc code (fst curr)) eqn:GET; [ destruct b | ]; try congruence].
  all: split; [constructor | ]; repeat simpl_length; repeat solver.
  all: unfold internal_state, label in *; rewrite PeanoNat.Nat.le_lteq in OUTBOUND; destruct OUTBOUND; try lia. 
  all: 
    replace (length code + length code) with (2 * length code) in * by lia;
    rewrite <- possible_size in *;
    destruct curr as [l0 b0] eqn:HCURR;
    inversion WFWQ; subst;
    pose proof (full_out code out (l0, b0) WFOUT H NODUP H2);
    congruence.
Qed.

Lemma ldfa_eps_bound:
  forall s code n,
    code_wf code (size code) ->
    ldfa_eps_inv code s n ->
    exists result, steps (epsilon_loop_rel code) s n (LDFA_Eps_Done result).
Proof.
  intros s code n WF INV. generalize dependent s. induction n using (strong_ind); intros.
  destruct s.
  2: { exists out. constructor. }
  specialize (ldfa_eps_progress code inp out workqueue) as [next STEP].
  specialize (ldfa_eps_decreases code _ next n WF STEP INV) as [newm [INV2 DECR]].
  specialize (H newm DECR next INV2) as [result STEPS].
  exists result. apply more_steps with (n:=S newm); try lia.
  econstructor; eauto.
Qed.

Definition eps_complexity (r:regex) : nat :=
  2 + 4 * (codesize r).
(* 1 + length wq + 2 * (2 * length c - length out) *)

Theorem ldfa_eps_initial_measure:
  forall inp r,
    pike_regex r ->
    ldfa_eps_inv (compilation' r) (initial_epsilon_state inp) (eps_complexity r).
Proof.
  intros inp r SUBSET.
  replace (eps_complexity r) with (eps_measure (compilation' r) (initial_epsilon_state inp)); unfold initial_epsilon_state, compilation'.
  - constructor; auto; unfold get_out, get_wq, in_range, initial_int_state; constructor; auto. apply (compilation_nonempty rer r).
  - unfold eps_complexity, eps_measure, initial_int_state. rewrite <- compilation_size; auto. unfold size, compilation'. simpl. lia. 
Qed.

Theorem ldfa_eps_complexity:
  forall (r:regex) (inp:input),
    (* for any supported regex r and input inp *)
    pike_regex r ->
    (* The initial state reaches a final state in at most (complexity r) steps. *)
    exists result, steps (epsilon_loop_rel (compilation' r))
                (initial_epsilon_state inp) (eps_complexity r) (LDFA_Eps_Done result).
Proof.
  intros r inp SUBSET.
  apply ldfa_eps_bound.
  - apply compiled_wf.
  - apply ldfa_eps_initial_measure; auto.
Qed.

Theorem ldfa_eps_init_terminates:
  forall r inp,
    pike_regex r ->
    exists result, clos_refl_trans _ (epsilon_loop_rel (compilation' r)) (initial_epsilon_state inp) (LDFA_Eps_Done result).
Proof.
  intros. eapply ldfa_eps_complexity in H as [result STEPS]; eauto.
  exists result. eapply steps_crt; eauto.
Qed.

Lemma eps_inv_measure:
  forall c s m,
    ldfa_eps_inv c s m -> ldfa_eps_inv c s (eps_measure c s).
Proof. intros. replace m with (eps_measure c s) in * by (inversion H; auto); auto. Qed.

Theorem eps_result_inv:
  forall c s1 s2 m,
  code_wf c (size c) ->
  clos_refl_trans _ (epsilon_loop_rel c) s1 s2 ->
  ldfa_eps_inv c s1 m -> 
  ldfa_eps_inv c s2 (eps_measure c s2).
Proof.
  intros c s1 s2 m WF STAR INV.
  apply eps_inv_measure in INV; clear m.
  revert INV.
  induction STAR as [x y STEP | x | x y z H1 IH1 H2 IH2]; intros INV.
  - destruct (ldfa_eps_decreases c x y _ WF STEP INV) as [m2 [INV2 _]].
    apply eps_inv_measure in INV2. exact INV2.
  - exact INV.
  - apply IH2. apply IH1. exact INV.
Qed.

(******* NEXT TERMINATION & PROGRESS ********)

Definition next_measure (st: ldfa_nextloop_state) : nat := 
  match st with
  | LDFA_Next_Running next current_pcs => 1 + length current_pcs
  | LDFA_Next_Done next found_match => 0
  end.

Definition get_next (st: ldfa_nextloop_state) : dfa_state := 
  match st with
  | LDFA_Next_Running next current_pcs => next
  | LDFA_Next_Done next found_match => next
  end.

Definition get_currpcs (st: ldfa_nextloop_state) : dfa_state := 
  match st with
  | LDFA_Next_Running next current_pcs => current_pcs
  | LDFA_Next_Done next found_match => []
  end.

Inductive ldfa_next_inv (c:code): ldfa_nextloop_state -> nat -> Prop :=
| nxt_inv: forall st
  (NODUPNEXT: NoDup (get_next st))
  (WFNEXT: in_range c (get_next st))
  (NODUPCURR: NoDup (get_currpcs st))
  (WFCURR: in_range c (get_currpcs st))
  ,
  ldfa_next_inv c st (next_measure st).

Theorem ldfa_next_decreases:
  forall code inp s1 s2 m1,
    code_wf code (size code) ->
    next_loop_rel code inp s1 s2 ->
    ldfa_next_inv code s1 m1 ->
    exists m2, ldfa_next_inv code s2 m2 /\ m2 < m1.
Proof.
  intros code inp s1 s2 m1 WFCODE STEP INV1.
  inversion STEP; inversion INV1; 
  exists (next_measure s2); subst;
  unfold get_next, get_currpcs, in_range, next_measure in *.
  all: split; [constructor | ]; repeat simpl_length; repeat solver.
  all: remember (LDFA_Eps_Running inp n [(fst pc + 1, CanExit)]) as s1.
  all: assert (EPS_INV1: ldfa_eps_inv code s1 (eps_measure code s1)) by
  (
    constructor; subst; unfold get_out, get_wq, in_range, next_step; auto;
    assert (In (fst pc + 1) (next_pcs (fst pc) (Consume cd)))
      by (unfold next_pcs; constructor; lia);
    constructor; auto;
    unfold code_wf, size in *;
    eapply WFCODE with (next:= (fst pc + 1)); eauto
  ).
  all: pose proof (eps_result_inv _ _ _ (eps_measure code s1) WFCODE EPSI EPS_INV1) as EPS_INV_OUT;
  inversion EPS_INV_OUT; subst; auto.
Qed.

Lemma next_inv_measure:
  forall c s m,
    ldfa_next_inv c s m -> ldfa_next_inv c s (next_measure s).
Proof. intros. replace m with (next_measure s) in * by (inversion H; auto); auto. Qed.

Theorem next_result_inv:
  forall c inp s1 s2 m,
  code_wf c (size c) ->
  clos_refl_trans _ (next_loop_rel c inp) s1 s2 ->
  ldfa_next_inv c s1 m -> 
  ldfa_next_inv c s2 (next_measure s2).
Proof.
  intros c inp s1 s2 m WF STAR INV.
  apply next_inv_measure in INV; clear m.
  revert INV.
  induction STAR as [x y STEP | x | x y z H1 IH1 H2 IH2]; intros INV.
  - destruct (ldfa_next_decreases c inp x y _ WF STEP INV) as [m2 [INV2 _]].
    apply next_inv_measure in INV2. exact INV2.
  - exact INV.
  - apply IH2. apply IH1. exact INV.
Qed.

Theorem ldfa_next_progress:
  forall c curr_st inp next current_pcs n,
  code_wf c (size c) ->
  (* valid current state *)
  curr_st = (LDFA_Next_Running next current_pcs) ->
  ldfa_next_inv c curr_st n ->
  exists next_state,
    next_loop_rel c inp curr_st next_state.
Proof.
  intros c curr_st inp next current_pcs n WF HCURR NEXT_INV; subst curr_st.
  destruct (current_pcs).
  - eexists; apply nlr_final; eauto.
  - destruct (get_pc c (fst i)) eqn:CURR_PC.
    2: { eexists; eapply nlr_skip; eauto; unfold is_nextloop_skip; rewrite CURR_PC; reflexivity. }
    destruct b;	simpl in *; 
    try match goal with
    | H : get_pc _ _ = Some Accept |- _ => eexists; apply nlr_accept; eauto
    | H : get_pc _ _ = Some KillThread |- _ => eexists; apply nlr_kill; eauto
    | H : get_pc _ _ = Some (Consume ?cd) |- _ => destruct (check_read rer cd inp forward) eqn:H_READ
    | H : _ |- _ => eexists; eapply nlr_skip; eauto; unfold is_nextloop_skip; rewrite CURR_PC; reflexivity
    end.
    2: { eexists; eapply nlr_noconsume; eauto. }
    assert (EPSI: exists out, clos_refl_trans _ (epsilon_loop_rel c) (LDFA_Eps_Running inp next ([(fst i + 1, CanExit)])) (LDFA_Eps_Done out)). 
    { 
      inversion NEXT_INV; subst st.
      assert (EPS_INV: ldfa_eps_inv c (LDFA_Eps_Running inp next [(fst i + 1, CanExit)]) (eps_measure c (LDFA_Eps_Running inp next [(fst i + 1, CanExit)]))).
      { 
        constructor; unfold get_out, in_range, get_next, get_currpcs, get_wq, code_wf in *; simpl in *; auto.
        constructor; auto; subst.
        apply WF with (pc:= (fst i)) (i:= Consume c0) (next:= fst (next_step i)); unfold next_step; simpl; [auto | left; lia].
      }
      subst; destruct (ldfa_eps_bound _ _ _ WF EPS_INV) as [res H_STEPS].
      exists res; eapply steps_crt; eauto.
    } 
    destruct EPSI as [out EPSI].
    eexists; eapply nlr_consume; eauto.
Qed.

Lemma ldfa_next_bound:
  forall s code inp n,
    code_wf code (size code) ->
    ldfa_next_inv code s n ->
    exists result found, steps (next_loop_rel code inp) s n (LDFA_Next_Done result found).
Proof.
  intros s code inp n WF INV. generalize dependent s. induction n using (strong_ind); intros.
  destruct s.
  2: { exists next, found_match. constructor. }
  specialize (ldfa_next_progress code (LDFA_Next_Running next current_pcs) inp next current_pcs n WF eq_refl INV) as [next_st STEP].
  specialize (ldfa_next_decreases code inp _ next_st n WF STEP INV) as [newm [INV2 DECR]].
  specialize (H newm DECR next_st INV2) as [result [found STEPS]].
  exists result, found. apply more_steps with (n:=S newm); try lia.
  econstructor; eauto.
Qed.


(******** LDFA TERMINATION & PROGRESS *********)

Definition ldfa_measure (st: ldfa_state) : nat := 
  match st with
  | LDFA curr inp ttab best => inpsize inp
  | LDFA_final res => 0
  end.

Definition get_curr (st: ldfa_state) : dfa_state := 
  match st with
  | LDFA curr inp ttab best => curr
  | LDFA_final res => []
  end.

Definition get_cache (st: ldfa_state) : transition_table := 
  match st with
  | LDFA curr inp ttab best => ttab
  | LDFA_final res => []
  end.

Definition ldfa_cache_inv (c:code) (ttab: transition_table) : Prop :=
  forall curr char next b, 
    get_trans ttab curr char = Some (next, b) -> 
    in_range c next /\ NoDup next.

Create HintDb ldfa.
Hint Unfold in_range get_currpcs get_next get_cache ldfa_cache_inv 
  get_curr get_trans get_out get_wq ldfa_cache_inv add_trans : ldfa.
Hint Resolve NoDup_nil (* empty_trans *) : ldfa.

Inductive ldfa_inv (c:code): ldfa_state -> nat -> Prop :=
| ldfa_inv_: forall st
  (VALIDCACHE: ldfa_cache_inv c (get_cache st))
  (NODUPCURR: NoDup (get_curr st))
  (WFCURR: in_range c (get_curr st)) 
  ,
  ldfa_inv c st (ldfa_measure st).

Ltac ldfa_decreases_solver :=
  match goal with 
  | H: get_trans (add_trans ?ttab ?curr ?char ?next ?b') ?curr0 ?char0 = Some (?next0, ?b) |- _ =>
    apply get_trans_add_trans_gen_inv in H; destruct H as [[EQCURR [EQCHAR [EQNEXT EQB]]] | OLDTRANS]; subst
  | VALIDCACHE :
    forall (curr : dfa_state) (char : Character) (next : dfa_state) (b : bool),
    get_trans ?ttab curr char = Some (next, b) -> in_range ?code next /\ NoDup next,
    OLDTRANS : get_trans ?ttab ?curr0 ?char0 = Some (?next0, ?b) 
    |- in_range ?code ?next0 /\ NoDup ?next0
    => eapply VALIDCACHE; eauto
  | COMP_NEXT :
    clos_refl_trans ldfa_nextloop_state (next_loop_rel ?code ?i)
    (LDFA_Next_Running [] ?curr) (LDFA_Next_Done ?next ?b),
    WF : code_wf ?code (size ?code) 
    |- _
    => 
    remember (LDFA_Next_Running [] curr) as s1;
    assert (S1_INV: ldfa_next_inv code s1 (next_measure s1)) by
    (constructor; unfold get_next, get_currpcs; subst; simpl in *; auto with ldfa);
    pose proof (next_result_inv code i _ _ _ WF COMP_NEXT S1_INV) as NEXT_INV;
    inversion NEXT_INV; subst; auto
  | _ => auto
  end.

Theorem ldfa_decreases:
  forall code s1 s2 m1,
    code_wf code (size code) ->
    ldfa_loop_rel code s1 s2 ->
    ldfa_inv code s1 m1 ->
    exists m2, ldfa_inv code s2 m2 /\ m2 < m1.
Proof.
  intros code s1 s2 m1 WF STEP INV1.
  inversion STEP; inversion INV1; 
  exists (ldfa_measure s2); subst.
  all: split; [constructor | ]; repeat simpl_length; try apply inpsize_strict; subst; try apply advance_input_decreases; auto with ldfa.
  all: unfold ldfa_cache_inv in *; intros; try (pose proof (empty_trans); congruence).
  1-4: destruct (VALIDCACHE _ _ _ _ CACHED_TRANS) as [H1 H2]; auto.
  all: subst next_ttab; repeat ldfa_decreases_solver.
Qed.

(* 	if advance input = some
    then exists next_char 
    TODO should be in char ?
*)
Lemma advance_next_char: forall i next_i
  (ADVANCE: advance_input i forward = Some next_i),
    exists char, next_char i = Some char.
Proof.
  intros.
  unfold advance_input, next_char, next_str in *.
  destruct i eqn:hi. destruct next eqn:hn; try congruence.
  eexists; eauto.
Qed.

Theorem ldfa_progress:
  forall c curr_st inp curr ttab best n,
  code_wf c (size c) ->
  (* from valid current state *)
  curr_st = (LDFA curr inp ttab best) ->
  ldfa_inv c curr_st n ->
  (* exists a next step *)
  exists next_state,
    ldfa_loop_rel c curr_st next_state.
Proof.
  intros c curr_st inp curr ttab best n WF HCURR INV; subst.
  destruct (advance_input inp forward) eqn:ADV.
  2: {
    destruct (dfa_state_hasmatch c curr) eqn:HASMATCH;
    eexists;
    [eapply ldfalr_final_match | apply ldfalr_final_nomatch];
    eauto.
  }
  specialize (advance_next_char _ _ ADV) as [ch H_NC].
  destruct (get_trans ttab curr ch) eqn:CACHE.
  - destruct p, b; eexists; [eapply ldfalr_cached_match | eapply ldfalr_cached_nomatch]; eauto.
  - assert (COMP_NEXT: exists next b, clos_refl_trans _ (next_loop_rel c inp) (LDFA_Next_Running [] curr) (LDFA_Next_Done next b)).
  {
    inversion INV.
    assert (NEXT_INV: ldfa_next_inv c (LDFA_Next_Running [] curr) (next_measure (LDFA_Next_Running [] curr))).
    {
      constructor; unfold get_curr, get_cache, get_next, get_currpcs in *; auto with ldfa.
    }
    destruct (ldfa_next_bound _ _ inp _ WF NEXT_INV) as [res [fm H_STEPS]].
    exists res, fm; eapply steps_crt; eauto.
  }
  destruct COMP_NEXT as [next [b STAR]]; destruct b; eexists; [eapply ldfalr_new_match | eapply ldfalr_new_nomatch]; eauto.
Qed.

Lemma ldfa_bound:
  forall s code n,
    code_wf code (size code) ->
    ldfa_inv code s n ->
    exists result, steps (ldfa_loop_rel code) s n (LDFA_final result).
Proof.
  intros s code n WF INV. generalize dependent s. induction n using (strong_ind); intros.
  destruct s.
  2: { exists res. constructor. }
  specialize (ldfa_progress code (LDFA curr inp ttab best) inp curr ttab best n WF eq_refl INV) as [next STEP].
  specialize (ldfa_decreases code _ next n WF STEP INV) as [newm [INV2 DECR]].
  specialize (H newm DECR next INV2) as [result STEPS].
  exists result. apply more_steps with (n:=S newm); try lia.
  econstructor; eauto.
Qed.

Lemma ldfa_inv_measure:
  forall c s m,
    ldfa_inv c s m -> ldfa_inv c s (ldfa_measure s).
Proof. intros. replace m with (ldfa_measure s) in * by (inversion H; auto); auto. Qed.

Theorem ldfa_result_inv:
  forall c s1 s2 m,
  code_wf c (size c) ->
  clos_refl_trans _ (ldfa_loop_rel c) s1 s2 ->
  ldfa_inv c s1 m -> 
  ldfa_inv c s2 (ldfa_measure s2).
Proof.
  intros c s1 s2 m WF STAR INV.
  apply ldfa_inv_measure in INV; clear m.
  revert INV.
  induction STAR as [x y STEP | x | x y z H1 IH1 H2 IH2]; intros INV.
  - destruct (ldfa_decreases c x y _ WF STEP INV) as [m2 [INV2 _]].
    apply ldfa_inv_measure in INV2. exact INV2.
  - exact INV.
  - apply IH2. apply IH1. exact INV.
Qed.

Theorem ldfa_initial_measure:
  forall inp r init_st,
    pike_regex r ->
    initial_ldfa_rel (compilation' r) inp init_st ->
    ldfa_inv (compilation' r) init_st (inpsize inp).
Proof.
  intros inp r init_st H_REG H_INIT.
  destruct H_INIT as [init_dfa_st [EPS_INIT H_INIT]].
  pose proof (ldfa_eps_initial_measure inp r H_REG) as INV_INIT.
  unfold epsilon_closure_rel, initial_epsilon_state in *.
  pose proof (compiled_wf rer r) as H_WF.
  pose proof (eps_result_inv _ _ _ _ H_WF EPS_INIT INV_INIT) as EPS_INV.
  inversion EPS_INV; subst.
  constructor; unfold get_curr, get_out, get_cache, ldfa_cache_inv in *; auto with ldfa.
  intros; pose proof (empty_trans); congruence.
Qed.

Theorem ldfa_complexity:
  forall (r:regex) (inp:input),
    (* for any supported regex r and input inp *)
    pike_regex r ->
    forall init_st, initial_ldfa_rel (compilation' r) inp init_st ->
    (* The initial state reaches a final state in at most (complexity r) steps. *)
    exists result, steps (ldfa_loop_rel (compilation' r))
                (init_st) (inpsize inp) (LDFA_final result).
Proof.
  intros r inp SUBSET init_st H_INIT.
  apply ldfa_bound.
  - apply compiled_wf.
  - apply ldfa_initial_measure; auto.
Qed.

Theorem ldfa_terminates:
  forall r inp,
    pike_regex r ->
    forall init_st, initial_ldfa_rel (compilation' r) inp init_st ->
    exists result, clos_refl_trans _ (ldfa_loop_rel (compilation' r)) (init_st) (LDFA_final result).
Proof.
  intros. eapply ldfa_complexity in H as [result STEPS]; eauto.
  exists result. eapply steps_crt; eauto.
Qed.

End LazyDFA.

(*****  EXAMPLE  *****)
From Linden Require Import Inst Semantics.Examples.
From Warblre Require Import Inst.
Require Import Stdlib.Strings.Ascii Stdlib.Strings.String.
Open Scope string_scope. 

Section Example.
  Definition a : Character.type := $ "a".
  Definition b : Character.type := $ "b".
  Example a_char : regex := Regex.Character (CdSingle a).
  Example b_char : regex := Regex.Character (CdSingle b).

  Example ab_regex: regex :=
    Sequence
      (Disjunction(a_char)(a_char))
      (b_char).

  Example ab_input: input := Input [a;b] [].
  Example end_input: input := Input [] [b;a].

  Example ab_code: code := @compilation _ (rer_of ab_regex) (nopeeking _) ab_regex.

  Ltac solv :=
    match goal with
    | SEEN: dfa_state_contains [] _ = true |- _ => edestruct dfa_contains_in as [h1 h2]; specialize (h1 SEEN); destruct h1
    | H: context[get_pc _ _] |- _ => simpl in H
    | _ => unfold is_epsilon_break, is_epsilon_skip in *; subst; try congruence
    end.

  Theorem ldfa_ab:
    forall init_st,
    initial_ldfa_rel (rer_of ab_regex) ab_code ab_input init_st ->
    clos_refl_trans _ (ldfa_loop_rel (rer_of ab_regex) ab_code) init_st (LDFA_final (Some end_input)).
  Proof.
    intros init_st H_INIT.
    destruct H_INIT as [init_dfa_st [EPS_INIT H_INIT]]; subst.
    unfold epsilon_closure_rel, initial_int_state in *. 
    apply clos_rt_rt1n in EPS_INIT.
    inversion_clear EPS_INIT; subst.
    inversion H; subst; repeat solv.
    inversion FORK_PC; subst; clear FORK_PC H NOTSEEN.
    inversion_clear H0; subst.
    inversion H; subst; repeat solv.
    { edestruct dfa_contains_in as [h1 h2]; specialize (h1 SEEN); destruct h1 as [h1 | h1]; [inversion h1 | apply in_nil in h1; contradiction]. }
    clear NOTSEEN BREAK_PCS H.
    inversion_clear H1; subst.
    inversion H; subst; repeat solv.
    { edestruct dfa_contains_in as [h1 h2]; specialize (h1 SEEN); destruct h1 as [h1 | h1].
      - inversion h1. 
      - inversion h1; inversion H1. }
    clear NOTSEEN BREAK_PCS H.
    inversion_clear H0; subst.
    inversion H; subst; repeat solv; clear H.
    apply clos_rt1n_rt in H1.
    apply rtc_eps_done in H1.
    inversion_clear H1; clear init_dfa_st.
    apply clos_rt1n_rt.
    eapply Relation_Operators.rt1n_trans.
    { 
      eapply ldfalr_new_nomatch with (char := a); simpl; eauto.
      apply clos_rt1n_rt; eapply Relation_Operators.rt1n_trans.
      {
        assert (get_pc ab_code 0 = Some (Fork NoPeek 1 3)) by auto.     
        apply nlr_skip; auto.
      }
      eapply Relation_Operators.rt1n_trans.
      {
        assert (get_pc ab_code 1 = Some (Consume (CdSingle 97))) by auto. 
        eapply nlr_consume ; eauto.
        unfold next_step; simpl.
        apply clos_rt1n_rt; eapply Relation_Operators.rt1n_trans.
        {
          assert (get_pc ab_code 2 = Some (Jmp 4)) by auto. 
          apply elr_jmp; simpl; auto.
        }
        eapply Relation_Operators.rt1n_trans.
        {
          assert (get_pc ab_code 4 = Some (Consume (CdSingle 98))) by auto.
          eapply elr_break; eauto.
        }
        eapply Relation_Operators.rt1n_trans.
        {
          eapply elr_final; eauto.
        }
        apply rt1n_refl.
      }
      simpl.
      eapply Relation_Operators.rt1n_trans.
      {
        assert (get_pc ab_code 3 = Some (Consume (CdSingle 97))) by auto. 
        eapply nlr_consume; eauto.
        apply clos_rt1n_rt; eapply Relation_Operators.rt1n_trans.
        {
          unfold next_step; simpl.
          eapply elr_seen; eauto.
        }
        eapply Relation_Operators.rt1n_trans.
        {
          eapply elr_final; eauto.
        }
        apply rt1n_refl.
      }
      eapply Relation_Operators.rt1n_trans.
      {
        eapply nlr_final; eauto.
      }
      apply rt1n_refl.
    }
    unfold add_trans.
    eapply Relation_Operators.rt1n_trans.
    {
      eapply ldfalr_new_nomatch with (char:=b); simpl; eauto.
      apply clos_rt1n_rt; eapply Relation_Operators.rt1n_trans.
      {
        assert (get_pc ab_code 2 = Some (Jmp 4)) by auto. 
        eapply nlr_skip; eauto.
      }
      eapply Relation_Operators.rt1n_trans.
      {
        assert (get_pc ab_code 4 = Some (Consume (CdSingle 98))) by auto. 
        assert (get_pc ab_code 5 = Some (Accept)) by auto.
        eapply nlr_consume; eauto.
        apply clos_rt1n_rt; eapply Relation_Operators.rt1n_trans.
        {
          unfold next_step; simpl.
          eapply elr_break; eauto.
        }
        eapply Relation_Operators.rt1n_trans.
        {
          eapply elr_final; eauto.
        }
        apply rt1n_refl.
      }
      eapply Relation_Operators.rt1n_trans.
      {
        eapply nlr_final; eauto.
      }
      apply rt1n_refl.
    }
    simpl.
    eapply Relation_Operators.rt1n_trans.
    {
      eapply ldfalr_final_match; eauto.
    }
    apply rt1n_refl.
Qed.

End Example.

(* 
(* input juste pour check les anchors 
    version initiale avec une fonction *)
Fixpoint epsilon_loop (c: code) (inp: input) (out: dfa_state) (workqueue: dfa_state) : dfa_state :=
    match workqueue with
    | nil => out (* once we're done with our workqueue, just return our "out" *)
    | curr :: tail => (* pas de current mutable, on va juste remettre à la head de la workqueue en fait *)
        if dfa_state_contains out curr then (* if state already in we don't explore it again *)
            epsilon_loop (c) (inp) (out) (tail) (* so new workqueue is tail, with curr popped *)
        else
        (* gotta remember we need to insert "curr" in "out" here, at the end !! *)
            let new_out := (out ++ [curr]) in
            match get_pc c (fst curr) with
            | None | Some (Consume _) | Some (SetRegOpen _) | Some (SetRegClose _) | Some (ResetRegs _) | Some (KillThread) | Some (Accept) => 
                epsilon_loop (c) (inp) (new_out) (tail) (* break : we go back to the workqueue pop after inserting curr at the end *)
            | Some (Fork out1 out2) => 
                epsilon_loop (c) (inp) (new_out) ([(out1, snd curr)] ++ tail ++ [(out2, snd curr)]) 
                (* we insert current in out, and head of workqueue is direct followup, but we also add the future explo at the tail *)
            | Some (Jmp l) => 
                epsilon_loop (c) (inp) (new_out) ((l, snd curr) :: tail)
            | Some (CheckAnchor anc) => 
                match anchor_satisfied rer anc inp with
                | false => epsilon_loop (c) (inp) (new_out) (tail) (* equiv break *)
                | true => epsilon_loop (c) (inp) (new_out) (((fst curr + 1), snd curr) :: tail)
                end
            | Some (BeginLoop) =>
                epsilon_loop (c) (inp) (new_out) ((fst curr + 1, CannotExit) :: tail)
            | Some (EndLoop l) =>
                match (snd curr) with
                | CannotExit => epsilon_loop (c) (inp) (new_out) (tail) (* break *)
                | CanExit => epsilon_loop (c) (inp) (new_out) ((l, CanExit) :: tail) (* canexit equiv to snd curr *)
                end
            end
    end.


(*
    Return the list (ordered by priority) of nfa states (constituant un dfa_state) reachable through epsilon transitions (without consuming input)
    from given nfa_start_state (with its boolean for nullable quantifier), and given the input to check the anchors
    attention ! on doit passer out, parce que le set est partagé entre les states du ldfa
*)
(* can be turned into relation easily / maybe has to be fixpoint, idk? *)
(* c'est juste une mini opti présente dans rust pour pas passer par la boucle mais ça donne le meme résultat, 
donc pour l'instant on fait sans, et peut etre on prouvera plus tard que ça fait bien le meme resultat et on remplacera *)
Definition epsilon_closure (c: code) (start: internal_state) (inp: input) (out: dfa_state) : dfa_state :=
    if is_epsilon c start then
        epsilon_loop c inp out [start] (* begin with just start state in workqueue *)
    else (* opti to not go thru the algo if it's not epsilon state *)
        [start]. (* just return out *) 

*)
