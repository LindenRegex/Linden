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
From Linden Require Import FunctionalUtils FunctionalSemantics. (* todo check *)
From Linden Require Import LazyDFA.

Section FunctionalLazyDFA.
  Context {params: LindenParameters}.
  (* Context {VMS: VMSeen}. *)
  Context (rer: RegExpRecord).  
  Context {disj: Disjoint rer}.

Definition ldfa_epsilon_step (c: code) (st: ldfa_epsilon_state) : ldfa_epsilon_state :=
  match st with
  | LDFA_Eps_Done _ => st
  | LDFA_Eps_Running inp out workqueue =>
    match workqueue with
    | nil => LDFA_Eps_Done out (* elr_final *) (* once we're done with our workqueue, just return our "out" *)
    | curr :: tail => (* pas de current mutable, on va juste remettre à la head de la workqueue en fait *)
      if dfa_state_contains out curr then (* if state already in we don't explore it again *)
        LDFA_Eps_Running (inp) (out) (tail) (* elr_seen *) (* so new workqueue is tail, with curr popped *)
      else
      (* gotta remember we need to insert "curr" in "out" here, at the end !! *)
        let new_out := (out ++ [curr]) in
        match get_pc c (fst curr) with
        | None | Some (Consume _) | Some (KillThread) | Some (Accept) => 
          LDFA_Eps_Running (inp) (new_out) (tail) (* elr_break *) (* break : we go back to the workqueue pop after inserting curr at the end *)
        | Some (Fork _ out1 out2) => 
          LDFA_Eps_Running (inp) (new_out) ((out1, snd curr) :: [(out2, snd curr)] ++ tail) (* elr_fork *)
          (* we insert current in out, and head of workqueue is direct followup, but we also add the future explo at the tail *)
        | Some (Jmp l) => 
          LDFA_Eps_Running (inp) (new_out) ((l, snd curr) :: tail) (* elr_jmp *)
        | Some (CheckAnchor anc) => 
          match anchor_satisfied rer anc inp with
          | false => LDFA_Eps_Running (inp) (new_out) (tail) (* elr_anc_unsat *) (* equiv break *)
          | true => LDFA_Eps_Running (inp) (new_out) (((fst curr + 1), snd curr) :: tail) (* elr_anc_sat *)
          end
        | Some (BeginLoop) =>
          LDFA_Eps_Running (inp) (new_out) ((fst curr + 1, CannotExit) :: tail) (* elr_bgnloop *)
        | Some (EndLoop l) =>
          match (snd curr) with
          | CanExit => LDFA_Eps_Running (inp) (new_out) ((l, CanExit) :: tail) (* elr_endloop_sat *) (* canexit equiv to snd curr *)
          | CannotExit => LDFA_Eps_Running (inp) (new_out) (tail) (* elr_endloop_unsat *) (* break *)
          end
        | Some (SetRegOpen _) | Some (SetRegClose _) | Some (ResetRegs _) => 
          LDFA_Eps_Running inp (out ++ [curr]) ((next_step curr) :: tail) (* elr_skip *)
        end
    end
  end.

(* looping the small step function until fuel runs out or a final state is reached *)
Fixpoint ldfa_epsilon_loop (c:code) (st:ldfa_epsilon_state) (fuel:nat) : ldfa_epsilon_state :=
  match st with
  | LDFA_Eps_Done _ => st
  | _ =>
    match fuel with
    | 0 => st
    | S fuel =>
      ldfa_epsilon_loop c (ldfa_epsilon_step c st) fuel
    end
  end.

Definition ldfa_eps_fuel (c:code) : nat := (2 + 4 * (size c)).

Lemma eps_fuel_complexity: forall (r:regex) (SUBSET: pike_regex r), eps_complexity r = ldfa_eps_fuel (compilation r). 
Proof. unfold eps_complexity, ldfa_eps_fuel, codesize. intros. rewrite compilation_size; auto. Qed.


Definition NextDead : ldfa_nextloop_state := (LDFA_Next_Done [] false).

Definition ldfa_next_step (c: code) (inp:input) (st: ldfa_nextloop_state) : ldfa_nextloop_state :=
  match st with
  | LDFA_Next_Done _ _ => st
  | LDFA_Next_Running n current_pcs =>
    match current_pcs with
    | [] => LDFA_Next_Done n false (* nlr_final *)
    | pc :: pcs =>
      match get_pc c (fst pc) with 
      | Some Accept => LDFA_Next_Done n true (* nlr_accept *)
      | Some (Consume cd) =>
        match (check_read rer cd inp forward) with
        | CanRead => 
          match ldfa_epsilon_loop c (LDFA_Eps_Running inp n ([(fst pc + 1, CanExit)])) (ldfa_eps_fuel c) with
          | LDFA_Eps_Done out => (LDFA_Next_Running (out) pcs) (* nlr_consume *)
          | _ => NextDead (* shouldnt happen *) 
          end
        | CannotRead => (LDFA_Next_Running n pcs) (* nlr_noconsume *)
        end
      | Some KillThread => NextDead (* nlr_kill *)
      | _ => (LDFA_Next_Running n pcs) (* nlr_skip *)
      end
    end
  end.

Fixpoint ldfa_next_loop (c:code) (inp:input) (st:ldfa_nextloop_state) (fuel:nat) : ldfa_nextloop_state :=
  match st with
  | LDFA_Next_Done _ _ => st
  | _ =>
    match fuel with
    | 0 => st
    | S fuel =>
      ldfa_next_loop c inp (ldfa_next_step c inp st) fuel
    end
  end.  

(* Fixpoint run_next_loop (c:code) (inp:input) (n current_pcs : dfa_state) : ldfa_nextloop_state :=
  match current_pcs with
  | [] => (LDFA_Next_Done n false) (* nlr_final *)
  | pc :: pcs => match get_pc c (fst pc) with 
    | Some Accept => LDFA_Next_Done n true (* nlr_accept *)
    | Some (Consume cd) =>
      match (check_read rer cd inp forward) with
      | CanRead => 
        match ldfa_epsilon_loop c (LDFA_Eps_Running inp n ([next_step pc])) (ldfa_eps_fuel c) with
        | LDFA_Eps_Done out => (run_next_loop c inp (out) pcs) (* nlr_consume *)
        | _ => NextDead (* shouldnt happen *) 
        end
      | CannotRead => (run_next_loop c inp n pcs) (* nlr_noconsume *)
      end
    | Some KillThread => NextDead (* nlr_kill *)
    | _ => (run_next_loop c inp n pcs) (* nlr_skip *)
    end
  end.

Definition ldfa_next_loop (c:code) (inp:input) (st:ldfa_nextloop_state) : ldfa_nextloop_state :=
  match st with
  | LDFA_Next_Done _ _ => st
  | LDFA_Next_Running n current_pcs => run_next_loop c inp n current_pcs
  end. *)

Definition LdfaDead : ldfa_state := (LDFA_final None).

Definition ldfa_main_step (c: code) (st: ldfa_state) : ldfa_state :=
  match st with
  | LDFA_final _ => st
  | LDFA curr inp ttab best => 
    match advance_input inp forward with
    | None =>
      if dfa_state_hasmatch c curr then
        LDFA_final (Some inp) (* ldfalr_final_match *)
      else
        LDFA_final best (* ldfalr_final_nomatch *)
    | Some next_i =>
      match next_char inp with
      | Some char =>
        match get_trans ttab curr char with
        | Some (next, true) => (LDFA next next_i ttab (Some inp)) (* ldfalr_cached_match *)
        | Some (next, false) => (LDFA next next_i ttab best) (* ldfalr_cached_nomatch *)
        | None => 
          match ldfa_next_loop c inp (LDFA_Next_Running [] curr) (1 + length curr) with
          | (LDFA_Next_Done next true) => (LDFA next next_i (add_trans ttab curr char next true) (Some inp)) (* ldfalr_new_match *)
          | (LDFA_Next_Done next false) => (LDFA next next_i (add_trans ttab curr char next false) best) (* ldfalr_new_nomatch *)
          | _ => (* shouldnt happen *) LdfaDead
          end
        end
      | _ => (* shouldnt happen *) LdfaDead
      end
    end
  end.

Fixpoint ldfa_main_loop (c:code) (st:ldfa_state) (fuel:nat) : ldfa_state :=
  match st with
  | LDFA_final _ => st
  | _ =>
    match fuel with
    | 0 => st
    | S fuel =>
      ldfa_main_loop c (ldfa_main_step c st) fuel
    end
  end.

(* Fixpoint run_main_loop (c:code) (curr: dfa_state) (inp: input) (ttab: transition_table) (best: option input) : ldfa_state :=
  match inpsize inp with
  | 1 => 
    if dfa_state_hasmatch c curr then
      LDFA_final (Some inp) (* ldfalr_final_match *)
    else
      LDFA_final best (* ldfalr_final_nomatch *)
  | _ =>
    match advance_input inp forward with
    | None => (* shouldnt happen *)
      if dfa_state_hasmatch c curr then
        LDFA_final (Some inp) (* ldfalr_final_match *)
      else
        LDFA_final best (* ldfalr_final_nomatch *)
    | Some next_i =>
      match next_char inp with
      | Some char =>
        match get_trans ttab curr char with
        | Some (next, true) => (run_main_loop c next next_i ttab (Some inp)) (* ldfalr_cached_match *)
        | Some (next, false) => (run_main_loop c next next_i ttab best) (* ldfalr_cached_nomatch *)
        | None => 
          match ldfa_next_loop c inp (LDFA_Next_Running [] curr) with
          | (LDFA_Next_Done next true) => (run_main_loop c next next_i (add_trans ttab curr char next true) (Some inp)) (* ldfalr_new_match *)
          | (LDFA_Next_Done next false) => (run_main_loop c next next_i (add_trans ttab curr char next false) best) (* ldfalr_new_nomatch *)
          | _ => (* shouldnt happen *) LdfaDead
          end
        end
      | _ => (* shouldnt happen *) LdfaDead
      end
    end
  end.

Definition ldfa_main_loop (c:code) (inp:input) (st:ldfa_state) : ldfa_state :=
  match st with
  | LDFA_final _ => st
  | LDFA curr inp ttab best => run_main_loop c curr inp ttab best
  end. *)


Definition initial_ldfa_state (c:code) (inp:input) : ldfa_state :=
  match (ldfa_epsilon_loop c (initial_epsilon_state inp) (ldfa_eps_fuel c)) with
  | LDFA_Eps_Done out => LDFA out inp [] None
  | _ => (* shouldnt happen *) LdfaDead
  end.

Inductive matchres : Type :=
| OutOfFuel
| Finished: option input -> matchres.

Definition getres (st:ldfa_state) : matchres :=
  match st with
  | LDFA_final best => Finished best
  | _ => OutOfFuel
  end.

(* Functional version of the lazy dfa *)
Definition lazydfa_match (r:regex) (inp:input) : matchres :=
  let code := compilation r in
  let fuel := inpsize inp in
  let init_st := initial_ldfa_state code inp in
  getres (ldfa_main_loop code init_st fuel).

(** * Smallstep correspondence  *)

Ltac match_destr:=
  match goal with
  | [ H : match ?x with _ => _ end = _  |- _ ] => let H := fresh "H" in destruct x eqn:H
  | H : _ |- context[match ?x with _ => _ end = _  ] => let H := fresh "H" in destruct x eqn:H
  end.

Ltac solver:=
  match goal with
  | [H: get_pc ?c ?pc = _ |- match get_pc ?c ?pc with _ => _ end = _ ] => rewrite H 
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
  | H: get_trans (add_trans ?ttab ?curr ?char ?next ?b') ?curr0 ?char0 = Some (?next0, ?b) |- _ =>
    apply get_trans_add_trans_gen_inv in H; destruct H as [[EQCURR [EQCHAR [EQNEXT EQB]]] | OLDTRANS]; subst
  | VALIDCACHE :
    forall (curr : dfa_state) (char : Character) (next : dfa_state) (b : bool),
    get_trans ?ttab curr char = Some (next, b) -> Forall (fun '(l, _) => l < length ?code) next /\ NoDup next,
    OLDTRANS : get_trans ?ttab ?curr0 ?char0 = Some (?next0, ?b) 
    |- Forall (fun '(l, _) => l < length ?code) ?next0 /\ NoDup ?next0
    => eapply VALIDCACHE; eauto
  | VALIDCACHE :
    forall (curr : dfa_state) (char : Character) (next : dfa_state) (b : bool),
    get_trans ?ttab curr char = Some (next, b) -> Forall (fun '(l, _) => l < length ?code) next /\ NoDup next,
    OLDTRANS : get_trans ?ttab ?curr0 ?char0 = Some (?next0, ?b) 
    |- _
    => try solve [specialize (VALIDCACHE _ _ _ _ OLDTRANS) as [TAB1 TAB2]; auto]
  | H : get_trans [] _ _ = Some _ |- _ => unfold get_trans in H; simpl in H; congruence
  | _ => unfold is_epsilon, is_epsilon_break, is_epsilon_skip, is_nextloop_skip, not, get_next, get_currpcs, in_range, get_cache, get_curr, ldfa_cache_inv in *; intros; subst; simpl in *; eauto
  end.

(****** EPSILON ******)

Inductive eps_final_state: ldfa_epsilon_state -> Prop :=
| lefinal: forall best, eps_final_state (LDFA_Eps_Done best).

Inductive epsres : Type :=
| EpsOutOfFuel
| EpsFinished: dfa_state -> epsres.

Definition eps_getres (st:ldfa_epsilon_state) : epsres :=
  match st with
  | LDFA_Eps_Done out => EpsFinished out
  | _ => EpsOutOfFuel
  end.

Definition ldfa_eps_match (r:regex) (inp:input) : epsres :=
  let code := compilation r in
  let fuel := ldfa_eps_fuel code in
  let init_st := initial_epsilon_state inp in
  eps_getres (ldfa_epsilon_loop code init_st fuel).

Theorem eps_func_step_correct:
  forall c st1 st2,
    ldfa_epsilon_step c st1 = st2 ->
    epsilon_loop_rel rer c st1 st2 \/ eps_final_state st1.
Proof.
  unfold ldfa_epsilon_step. intros c st1 st2 H.
  repeat match_destr; subst; try solve[left; constructor; repeat solver].
  5: right; constructor.
  all: left.
  - eapply elr_anc_sat; eauto.
  - eapply elr_anc_unsat; eauto.
  - eapply elr_fork ; eauto.
  - eapply elr_endloop_unsat; eauto.
Qed.

Corollary eps_func_step_not_final:
  forall c inp out wq,
    epsilon_loop_rel rer c (LDFA_Eps_Running inp out wq) (ldfa_epsilon_step c (LDFA_Eps_Running inp out wq)).
Proof.
  intros. specialize (eps_func_step_correct c (LDFA_Eps_Running inp out wq) _ (@eq_refl _ _)).
  intros [H|H]; auto. inversion H.
Qed.

Theorem eps_loop_trc:
  forall c st1 st2 fuel,
    ldfa_epsilon_loop c st1 fuel = st2 ->
    clos_refl_trans_1n _ (epsilon_loop_rel rer c) st1 st2.
Proof.
  intros c st1 st2 fuel H.
  generalize dependent st1. induction fuel; intros; simpl in H.
  { destruct st1; inversion H. constructor. constructor. }
  match_destr; subst.
  - econstructor; eauto. apply eps_func_step_not_final.
  - constructor.
Qed.

Theorem eps_loop_steps:
  forall c st1 fuel st2,
    ldfa_epsilon_loop c st1 fuel = st2 ->
    steps (epsilon_loop_rel rer c) st1 fuel st2.
Proof.
  intros.
  generalize dependent st1. induction fuel; intros; simpl in H.
  { destruct st1; inversion H. constructor. constructor. }
  match_destr; subst.
  - econstructor; eauto. apply eps_func_step_not_final.
  - constructor.
Qed.

Lemma eps_step_loop:
  forall c st1 st2 fuel,
    epsilon_loop_rel rer c st1 st2 ->
    ldfa_epsilon_loop c st1 (S fuel) = ldfa_epsilon_loop c st2 fuel.
Proof.
  intros c st1 st2 fuel H. destruct H; simpl in *;
    try now rewrite ?SEEN, ?NOTSEEN, ?FORK_PC, ?JMP_PC, ?ANC_PC, ?ANC_UNSAT, ?ANC_SAT, ?BGNLOOP_PC, ?ENDLOOP_PC, ?ENDLOOP_EXIT, ?ENDLOOP_BLOCKED.
    all:unfold is_epsilon_break, is_epsilon_skip in *; destruct (get_pc c (fst curr)); destruct b; rewrite NOTSEEN; try congruence; auto.
Qed.

Theorem eps_steps_loop:
  forall c st1 st2 fuel,
    steps (epsilon_loop_rel rer c) st1 fuel (LDFA_Eps_Done st2) ->
    ldfa_epsilon_loop c st1 fuel = (LDFA_Eps_Done st2).
Proof.
  intros. remember (LDFA_Eps_Done st2) as result.
  induction H; subst.
  - destruct n; simpl; auto.
  - destruct x.
    2: { inversion STEP. }
    erewrite eps_step_loop; eauto.
Qed.

(* when the function finishes, it returns the correct result *)
Theorem eps_match_correct:
  forall r inp result,
    ldfa_eps_match r inp = EpsFinished result ->
    clos_refl_trans_1n _ (epsilon_loop_rel rer (compilation r)) (initial_epsilon_state inp) (LDFA_Eps_Done result).
Proof.
  unfold ldfa_eps_match, eps_getres. intros.
  match_destr; inversion H; subst.
  eapply eps_loop_trc; eauto.
Qed.

(* the function always terminates *)
Theorem eps_match_terminates:
  forall r inp,
    pike_regex r ->
    exists result, ldfa_eps_match r inp = EpsFinished result.
Proof.
  intros r inp SUBSET. unfold ldfa_eps_match. rewrite <- eps_fuel_complexity; auto.
  eapply ldfa_eps_complexity with (rer:=rer) (disj:=disj) (r:=r) (inp:=inp) in SUBSET as [result STEPS].
  exists result. apply eps_steps_loop in STEPS. rewrite STEPS. auto.
Qed.

Theorem eps_validstart_terminates:
  forall c st
  (WF: code_wf c (size c))
  (EPS_INV: ldfa_eps_inv c st (eps_measure c st))
  (STARTWQ: length (get_wq st) <= 1), (* could be nodup wq *)
    exists out, ldfa_epsilon_loop c st (ldfa_eps_fuel c) = LDFA_Eps_Done out.
Proof.
  intros.
  pose proof (ldfa_eps_bound rer _ _ _ WF EPS_INV) as [res STEPS].
  exists res.
  apply eps_steps_loop.
  assert ((eps_measure c st) <= ldfa_eps_fuel c).
  {
    inversion EPS_INV; subst.
    pose proof (out_size _ _ NODUP WFOUT) as OUTLENGTH.
    unfold eps_measure, ldfa_eps_fuel, size, get_out, get_wq in *.
    destruct st; lia.
  }
  apply more_steps with (n:=(eps_measure c st)); auto.
Qed.

Theorem eps_funcloop_inv:
  forall c st fuel st'
  (WF: code_wf c (size c))
  (EPS_INV: ldfa_eps_inv c st (eps_measure c st))
  (LOOP: ldfa_epsilon_loop c st fuel = st'),
    ldfa_eps_inv c st' (eps_measure c st').
Proof.
  intros.
  eapply eps_result_inv; eauto.
  apply eps_loop_steps in LOOP.
  eapply steps_crt; eauto.
Qed.

Lemma eps_init_inv:
  forall r inp
  (SUBSET : pike_regex r),
  exists eps_res, ldfa_epsilon_loop (compilation r) (initial_epsilon_state inp) (ldfa_eps_fuel (compilation r)) = LDFA_Eps_Done eps_res
  /\ ldfa_eps_inv (compilation r) (LDFA_Eps_Done eps_res) (eps_measure (compilation r) (LDFA_Eps_Done eps_res)).
Proof.
  intros.
  pose proof (compiled_wf rer r) as WF.
  pose proof (ldfa_eps_complexity _ _ inp SUBSET) as [eps_res EPS_STEPS].
  apply eps_steps_loop in EPS_STEPS.
  rewrite eps_fuel_complexity in EPS_STEPS; auto.
  exists eps_res; split; auto.
  pose proof (ldfa_eps_initial_measure _ inp _ SUBSET) as EPS_INV.
  rewrite eps_fuel_complexity in EPS_INV; auto.
  replace (ldfa_eps_fuel (@compilation params rer disj r)) with (eps_measure (compilation r) (initial_epsilon_state inp)) in *
  by (unfold eps_measure, initial_epsilon_state, ldfa_eps_fuel, size; simpl; lia).
  pose proof (eps_funcloop_inv _ _ _ _ WF EPS_INV EPS_STEPS) as EPSDONE_INV.
  auto.
Qed.

(* Theorem eps_loop_fuel:
  forall c s1 s2
  (EPSI : clos_refl_trans ldfa_epsilon_state (epsilon_loop_rel rer c) (s1) (s2))
  (EPSINV : ldfa_eps_inv c (s1) (eps_measure c (s1))),
  steps (epsilon_loop_rel rer c) s1 (ldfa_eps_fuel c) s2.
Proof.
  intros. *)


(****** NEXT ******)

Inductive next_final_state: ldfa_nextloop_state -> Prop :=
| lnfinal: forall next fm, next_final_state (LDFA_Next_Done next fm).
(* 
Inductive nextres : Type :=
| NextOutOfFuel
| NextFinished: dfa_state -> bool -> nextres.

Definition next_getres (st:ldfa_nextloop_state) : nextres :=
  match st with
  | LDFA_Next_Done next fm => NextFinished next fm
  | _ => NextOutOfFuel
  end.

Definition ldfa_next_match (r:regex) (inp:input) : nextres :=
  let code := compilation r in
  let fuel := next_complexity r in
  let init_st := initial_next_state inp in
  next_getres (ldfa_next_loop code init_st fuel). *)

Lemma next_eps_inv:
  forall c inp next i d c0
  (WF: code_wf c (size c))
  (GETCURRCONSUME: get_pc c (fst i) = Some (Consume c0))
  (NEXT_INV: ldfa_next_inv c (LDFA_Next_Running next (i :: d)) (next_measure (LDFA_Next_Running next (i :: d)))),
    ldfa_eps_inv c (LDFA_Eps_Running inp next [(fst i + 1, CanExit)]) (eps_measure c (LDFA_Eps_Running inp next [(fst i + 1, CanExit)])).
Proof.
  intros.
  inversion NEXT_INV.
  constructor; subst; unfold get_out, get_wq, in_range in *; auto;
  assert (In (fst i + 1) (next_pcs (fst i) (Consume c0)))
    by (unfold next_pcs; constructor; lia);
  constructor; auto;
  eapply WF with (next:= (fst i + 1)); eauto.
Qed.  

Theorem next_func_step_correct:
  forall c inp st1 st2
  (WF: code_wf c (size c))
  (INV: ldfa_next_inv c st1 (next_measure st1)),
    ldfa_next_step c inp st1 = st2 ->
    next_loop_rel rer c inp st1 st2 \/ next_final_state st1.
Proof.
  unfold ldfa_next_step. intros.
  repeat match_destr; subst; try solve[left; constructor; repeat solver].
  4: right; constructor.
  all: left.
  - (* contradiction *) 
    assert (EPS_INV: ldfa_eps_inv c (LDFA_Eps_Running inp next [(fst i + 1, CanExit)]) (eps_measure c (LDFA_Eps_Running inp next [(fst i + 1, CanExit)])))
    by (apply (next_eps_inv c inp _ _ _ _ WF H2 INV)).
    assert (LENWQ: length [(fst i + 1, CanExit)] <= 1) by auto.
    pose proof (eps_validstart_terminates _ _ WF EPS_INV LENWQ) as [out' loop].
    congruence.
  - eapply nlr_consume; eauto. apply clos_rt1n_rt. eapply eps_loop_trc; eauto.
  - eapply nlr_noconsume; eauto.
Qed.

Corollary next_func_step_not_final:
  forall c inp next curr_pcs
  (WF: code_wf c (size c))
  (INV: ldfa_next_inv c (LDFA_Next_Running next curr_pcs) (next_measure (LDFA_Next_Running next curr_pcs))),
    next_loop_rel rer c inp (LDFA_Next_Running next curr_pcs) (ldfa_next_step c inp (LDFA_Next_Running next curr_pcs)).
Proof.
  intros. specialize (next_func_step_correct c inp (LDFA_Next_Running next curr_pcs) _ WF INV (@eq_refl _ _)).
  intros [H|H]; auto. inversion H.
Qed.

Lemma func_next_inv:
  forall c inp s1
  (WF: code_wf c (size c)),
  ldfa_next_inv c s1 (next_measure s1) ->
    ldfa_next_inv c (ldfa_next_step c inp s1) (next_measure (ldfa_next_step c inp s1)).
Proof.
  intros. inversion H; subst.
  destruct s1; unfold get_next, get_currpcs, ldfa_next_step in *; auto.
  destruct current_pcs. constructor; auto.
  destruct (get_pc c (fst i)) eqn:GETCURR.
  2: constructor; repeat solver.
  destruct b; try solve [constructor; repeat solver].
  destruct (check_read rer c0 inp forward); try solve [constructor; repeat solver].
  assert (EPSINV: ldfa_eps_inv c (LDFA_Eps_Running inp next [(fst i + 1, CanExit)]) (eps_measure c (LDFA_Eps_Running inp next [(fst i + 1, CanExit)])))
  by apply (next_eps_inv c inp _ _ _ _ WF GETCURR H). 
  assert (length [(fst i + 1, CanExit)] <= 1) as LEN by auto.
  pose proof (eps_validstart_terminates _ _  WF EPSINV LEN) as [res EPSLOOP].
  pose proof (eps_funcloop_inv _ _ _ _ WF EPSINV EPSLOOP) as RESINV.
  inversion RESINV; subst.
  rewrite EPSLOOP; constructor; try solve [repeat solver].
Qed.

Theorem next_loop_trc:
  forall c inp s1 s2 fuel
  (WF: code_wf c (size c))
  (INV: ldfa_next_inv c s1 (next_measure s1)),
    ldfa_next_loop c inp s1 fuel = s2 ->
    clos_refl_trans_1n _ (next_loop_rel rer c inp) s1 s2.
Proof.
  intros.
  generalize dependent s1. induction fuel; intros; simpl in H.
  { destruct s1; inversion H. constructor. constructor. }
  match_destr; subst.
  - econstructor; eauto. apply next_func_step_not_final; auto. apply IHfuel; auto.
    apply func_next_inv; auto.
  - constructor.
Qed.

Theorem next_loop_steps:
  forall c inp st1 fuel st2
  (WF: code_wf c (size c))
  (INV: ldfa_next_inv c st1 (next_measure st1)),
    ldfa_next_loop c inp st1 fuel = st2 ->
    steps (next_loop_rel rer c inp) st1 fuel st2.
Proof.
  intros.
  generalize dependent st1. induction fuel; intros; simpl in H.
  { destruct st1; inversion H. constructor. constructor. }
  match_destr; subst.
  - econstructor; eauto. apply next_func_step_not_final; auto. apply IHfuel; auto. apply func_next_inv; auto.
  - constructor.
Qed.

Lemma next_step_loop:
  forall c inp s1 s2 fuel
  (WF: code_wf c (size c))
  (INV: ldfa_next_inv c s1 (next_measure s1)),
    next_loop_rel rer c inp s1 s2 ->
    ldfa_next_loop c inp s1 (S fuel) = ldfa_next_loop c inp s2 fuel.
Proof.
  intros. destruct H;
  try solve [simpl in *; now rewrite ?ACCEPT_PC, ?CONSUME_PC, ?CANT_READ_CHAR, ?KILL_PC].
  - cbn [ldfa_next_loop]. cbn [ldfa_next_step]. rewrite CONSUME_PC, CAN_READ_CHAR. 
    assert (WQL: length (get_wq (LDFA_Eps_Running inp n [next_step pc])) <= 1) by auto.
    pose proof (next_eps_inv _ inp _ _ _ _ WF CONSUME_PC INV) as EPSINV.
    pose proof (eps_validstart_terminates _ _ WF EPSINV WQL) as [out' LOOP].
    rewrite LOOP.
    apply (eps_loop_trc) in LOOP. apply clos_rt1n_rt in LOOP.
    pose proof (epsilon_rtc_deterministic _ _ _ _ _ EPSI LOOP); subst; auto.
  - unfold is_nextloop_skip in *. simpl in *. 
    destruct (get_pc c (fst pc)); destruct b; try congruence; auto.
Qed.

Theorem next_steps_loop:
  forall c inp s1 s2 fm fuel
  (WF: code_wf c (size c))
  (INV: ldfa_next_inv c s1 (next_measure s1)),
    steps (next_loop_rel rer c inp) s1 fuel (LDFA_Next_Done s2 fm) ->
    ldfa_next_loop c inp s1 fuel = (LDFA_Next_Done s2 fm).
Proof.
  intros. remember (LDFA_Next_Done s2 fm) as result.
  induction H; subst.
  - destruct n; simpl; auto.
  - destruct x.
    2: { inversion STEP. }
    erewrite next_step_loop; eauto.
    apply IHsteps; auto.
    remember (LDFA_Next_Running next current_pcs) as x.
    pose proof (func_next_inv c inp _ WF INV) as YINV.
    replace y with (ldfa_next_step c inp x) in *; auto; subst.
    pose proof (next_func_step_not_final _ inp _ _ WF INV).
    pose proof (ldfa_next_deterministic _ _ _ _ _ _ STEP H0).
    auto.
Qed.

Theorem next_valid_terminates:
  forall c inp st
  (WF: code_wf c (size c))
  (NEXT_INV: ldfa_next_inv c st (next_measure st)),
    exists out fm, ldfa_next_loop c inp st (next_measure st) = LDFA_Next_Done out fm.
Proof.
  intros.
  pose proof (ldfa_next_bound rer _ _ inp _ WF NEXT_INV) as [res [found STEPS]].
  exists res, found.
  apply next_steps_loop; auto.
Qed.

Theorem next_funcloop_inv:
  forall c inp st fuel st'
  (WF: code_wf c (size c))
  (EPS_INV: ldfa_next_inv c st (next_measure st))
  (LOOP: ldfa_next_loop c inp st fuel = st'),
    ldfa_next_inv c st' (next_measure st').
Proof.
  intros.
  eapply next_result_inv; eauto.
  apply next_loop_steps in LOOP; auto;
  eapply steps_crt; eauto.
Qed.

(* 
(* when the function finishes, it returns the correct result *)
Theorem next_match_correct:
  forall r inp result,
    ldfa_next_match r inp = NextFinished result ->
    clos_refl_trans_1n _ (next_loop_rel rer (compilation r)) (initial_next_state inp) (LDFA_Next_Done result).
Proof.
  unfold ldfa_next_match, next_getres. intros.
  match_destr; inversion H; subst.
  eapply next_loop_trc; eauto.
Qed.

(* the function always terminates *)
Theorem next_match_terminates:
  forall r inp,
    pike_regex r ->
    exists result, ldfa_next_match r inp = NextFinished result.
Proof.
  intros r inp SUBSET. unfold ldfa_next_match.
  eapply ldfa_next_complexity with (rer:=rer) (disj:=disj) (r:=r) (inp:=inp) in SUBSET as [result STEPS].
  exists result. apply next_steps_loop in STEPS. rewrite STEPS. auto.
Qed. *)

(****** MAIN *******)

Inductive final_state: ldfa_state -> Prop :=
| lfinal: forall best, final_state (LDFA_final best).

Theorem main_next_inv:
  forall c curr inp ttab best
  (WF : code_wf c (size c))
  (INV : ldfa_inv c (LDFA curr inp ttab best) (ldfa_measure (LDFA curr inp ttab best))),
    ldfa_next_inv c (LDFA_Next_Running [] curr) (next_measure (LDFA_Next_Running [] curr)).
Proof.
  intros; inversion INV; constructor; unfold get_next, get_currpcs; subst; simpl in *; repeat solver.
Qed.

Theorem main_func_step_correct:
  forall c s1 s2
  (WF: code_wf c (size c))
  (INV: ldfa_inv c s1 (ldfa_measure s1)),
    ldfa_main_step c s1 = s2 ->
    ldfa_loop_rel rer c s1 s2 \/ final_state s1.
Proof.
  unfold ldfa_main_step. intros.
  repeat match_destr; subst; try solve[left; constructor; auto].
  7: right; constructor.
  all: left.
  - eapply ldfalr_cached_match; eauto.
  - eapply ldfalr_cached_nomatch; eauto.
  - (* contradiction *) 
    pose proof (main_next_inv _ _ _ _ _ WF INV) as NEXT_INV.
    pose proof (next_valid_terminates _ inp _ WF NEXT_INV) as [out [fm NEXTLOOP]].
    unfold next_measure in *.
    congruence.
  - eapply ldfalr_new_match; eauto. apply clos_rt1n_rt; eapply next_loop_trc; eauto. eapply main_next_inv; eauto. 
  - eapply ldfalr_new_nomatch; eauto. apply clos_rt1n_rt; eapply next_loop_trc; eauto; eapply main_next_inv; eauto.
  - destruct (advance_next_char inp i H1) as [ch h]; congruence.
Qed.

Corollary main_func_step_not_final:
  forall c curr i ttab best s1
  (H1: s1 = (LDFA curr i ttab best))
  (WF: code_wf c (size c))
  (INV: ldfa_inv c s1 (ldfa_measure s1)),
    ldfa_loop_rel rer c s1 (ldfa_main_step c s1).
Proof.
  intros. specialize (main_func_step_correct c s1 _ WF INV (@eq_refl _ _)).
  intros [H|H]; auto. subst; inversion H.
Qed.

Lemma func_main_inv:
  forall c s1
  (WF: code_wf c (size c))
  (INV1: ldfa_inv c s1 (ldfa_measure s1)),
    ldfa_inv c (ldfa_main_step c s1) (ldfa_measure (ldfa_main_step c s1)).
Proof.
  intros. inversion INV1; subst.
  destruct s1; unfold get_cache, get_curr, ldfa_main_step in *; auto.
  destruct (advance_input inp forward) eqn:H_ADV. 
  2: {
    destruct (dfa_state_hasmatch c curr); constructor; repeat solver. 
  }
  destruct (next_char inp) eqn:H_CHAR.
  2: pose proof (advance_next_char _ _ H_ADV) as [ch h]; congruence.
  destruct (get_trans ttab curr t) eqn:H_TRANS.
  - destruct p; destruct b; constructor; repeat solver.
  - pose proof (main_next_inv _ _ _ _ _ WF INV1) as NEXT_INV.
    pose proof (next_valid_terminates _ inp _ WF NEXT_INV) as [out [fm NEXTTERM]].
    unfold next_measure in NEXTTERM; rewrite NEXTTERM.
    pose proof (next_funcloop_inv _ _ _ _ _ WF NEXT_INV NEXTTERM) as NEXT_INV_DONE.
    inversion NEXT_INV_DONE; subst.
    destruct fm; constructor; repeat solver.
Qed.

Theorem main_loop_trc:
  forall c s1 s2 fuel
  (WF: code_wf c (size c))
  (INV: ldfa_inv c s1 (ldfa_measure s1)),
    ldfa_main_loop c s1 fuel = s2 ->
    clos_refl_trans_1n _ (ldfa_loop_rel rer c) s1 s2.
Proof.
  intros.
  generalize dependent s1. induction fuel; intros; simpl in H.
  { destruct s1; inversion H. constructor. constructor. }
  match_destr; subst.
  - econstructor; eauto. eapply main_func_step_not_final with (i:=inp); eauto. apply IHfuel; auto. apply func_main_inv; auto.
  - constructor.
Qed.

Theorem main_loop_steps:
  forall c st1 fuel st2
  (WF: code_wf c (size c))
  (INV: ldfa_inv c st1 (ldfa_measure st1)),
    ldfa_main_loop c st1 fuel = st2 ->
    steps (ldfa_loop_rel rer c) st1 fuel st2.
Proof.
  intros.
  generalize dependent st1. induction fuel; intros; simpl in H.
  { destruct st1; inversion H. constructor. constructor. }
  match_destr; subst.
  - econstructor; eauto. eapply main_func_step_not_final; eauto. apply IHfuel; auto. apply func_main_inv; auto.
  - constructor.
Qed.

Lemma main_step_loop:
  forall c s1 s2 fuel
  (WF: code_wf c (size c))
  (INV: ldfa_inv c s1 (ldfa_measure s1)),
    ldfa_loop_rel rer c s1 s2 ->
    ldfa_main_loop c s1 (S fuel) = ldfa_main_loop c s2 fuel.
Proof.
  intros. destruct H; try solve [simpl in *;
    try now rewrite ?EOI, ?HAS_MATCH, ?NO_MATCH, ?NEXT_CHAR, ?CACHED_TRANS, ?ADVANCE].
  all: cbn [ldfa_main_loop]; cbn [ldfa_main_step]; rewrite ADVANCE, NEXT_CHAR, NOT_CACHED_TRANS; subst next_ttab;
  pose proof (main_next_inv _ _ _ _ _ WF INV) as NEXTINV;
  pose proof (next_valid_terminates _ i _ WF NEXTINV) as [out [fm NEXTTERM]];
  unfold next_measure in NEXTTERM; rewrite NEXTTERM.
  all: apply (next_loop_trc) in NEXTTERM; auto; apply clos_rt1n_rt in NEXTTERM;
  pose proof (next_rtc_deterministic _ _ _ _ _ _ _ _ COMP_NEXT NEXTTERM) as [HNEXT HFM]; subst; auto.
Qed.

Theorem main_steps_loop:
  forall c s1 s2 fuel
  (WF: code_wf c (size c))
  (INV: ldfa_inv c s1 (ldfa_measure s1)),
    steps (ldfa_loop_rel rer c) s1 fuel (LDFA_final s2) ->
    ldfa_main_loop c s1 fuel = (LDFA_final s2).
Proof.
  intros. remember (LDFA_final s2) as result.
  induction H; subst.
  - destruct n; simpl; auto.
  - destruct x.
    2: { inversion STEP. }
    erewrite main_step_loop; eauto.
    apply IHsteps; auto.
    remember (LDFA curr inp ttab best) as x.
    pose proof (func_main_inv c _ WF INV) as YINV.
    replace y with (ldfa_main_step c x) in *; auto.
    pose proof (main_func_step_not_final _ _ _ _ _ _ Heqx WF INV).
    pose proof (ldfa_deterministic _ _ _ _ _ STEP H0).
    auto.
Qed.

Theorem main_funcloop_inv:
  forall c st fuel st'
  (WF: code_wf c (size c))
  (INV: ldfa_inv c st (ldfa_measure st))
  (LOOP: ldfa_main_loop c st fuel = st'),
    ldfa_inv c st' (ldfa_measure st').
Proof.
  intros.
  eapply ldfa_result_inv; eauto.
  apply main_loop_steps in LOOP; auto;
  eapply steps_crt; eauto.
Qed.

Lemma init_equiv:
  forall r inp (SUBSET: pike_regex r) init_st,
    initial_ldfa_rel rer (compilation r) inp init_st
    <-> init_st = initial_ldfa_state (compilation r) inp.
Proof.
  unfold initial_ldfa_rel, initial_ldfa_state, epsilon_closure_rel ; split; intros.
  - destruct H as [initial_ldfa_state [EPSI INIT]].
    pose proof (eps_init_inv _ inp SUBSET) as [eps_res [EPSINIT EPSINV]].
    rewrite EPSINIT, INIT.
    enough (initial_ldfa_state = eps_res); subst; auto.
    apply eps_loop_trc, clos_rt1n_rt in EPSINIT.
    eapply (epsilon_rtc_deterministic); eauto.
  - pose proof (eps_init_inv _ inp SUBSET) as [eps_res [EPSINIT EPSINV]].
    rewrite EPSINIT in H.
    exists eps_res; split; auto.
    apply eps_loop_trc, clos_rt1n_rt in EPSINIT; auto.
Qed.

(* when the function finishes, it returns the correct result *)
Theorem ldfa_match_correct:
  forall r inp result
    (SUBSET: pike_regex r),
    lazydfa_match r inp = Finished result ->
    clos_refl_trans_1n _ (ldfa_loop_rel rer (compilation r)) (initial_ldfa_state (compilation r) inp) (LDFA_final result).
Proof.
  unfold lazydfa_match, getres, initial_ldfa_state; intros.
  pose proof (compiled_wf rer r) as WF.
  pose proof (eps_init_inv _ inp SUBSET) as [esp_res [EPS_STEPS EPSDONE_INV]].
  rewrite EPS_STEPS in H.
  rewrite EPS_STEPS.
  match_destr; inversion H; subst.
  eapply main_loop_trc; eauto.
  inversion EPSDONE_INV; subst.
  constructor; repeat solver.
Qed.

(* the function always terminates *)
Theorem ldfa_match_terminates:
  forall r inp,
    pike_regex r ->
    exists result, lazydfa_match r inp = Finished result.
Proof.
  intros r inp SUBSET. unfold lazydfa_match. 
  pose proof (init_equiv r inp SUBSET (initial_ldfa_state (compilation r) inp)) as [_ INIT]; specialize (INIT eq_refl).
  remember (initial_ldfa_state (compilation r) inp) as init_st.
  pose proof (SUBSET) as SUBSET'.
  eapply ldfa_complexity with (rer:=rer) (disj:=disj) (r:=r) (inp:=inp) in SUBSET as [result STEPS]; eauto.
  exists result ; apply main_steps_loop in STEPS. rewrite STEPS; auto. apply compiled_wf.
  pose proof (ldfa_initial_measure _ _ _ _ SUBSET' INIT).
  enough ((inpsize inp) = (ldfa_measure init_st)). rewrite <- H0; auto.
  rewrite Heqinit_st. unfold ldfa_measure, initial_ldfa_state.
  pose proof (eps_init_inv _ inp SUBSET') as [eps_res [EPSLOOP EPSINV]].
  rewrite EPSLOOP.
  auto.
Qed.

End FunctionalLazyDFA.


(* example *)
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
  Example b_a_input: input := Input [b] [a].
  Example end_input: input := Input [] [b;a].

  Example ab_code: code := @compilation _ (rer_of ab_regex) (nopeeking _) ab_regex.

  Compute lazydfa_match (rer_of ab_regex) ab_regex ab_input.
  
  Example paper_regex : regex := Sequence (Group 1 (Disjunction (greedy_star a_char) a_char)) b_char.

  Compute lazydfa_match (rer_of paper_regex) paper_regex ab_input.

  Example nq_regex: regex :=
    greedy_star(Sequence
                  (Disjunction(a_char)(Epsilon))
                  (Disjunction(Epsilon)(b_char))).

  Compute lazydfa_match (rer_of nq_regex) nq_regex ab_input.                                                                                                                                                                                                                                                                                           

  Example nq_bytecode := [Fork NoPeek 1 10; BeginLoop; ResetRegs []; Fork NoPeek 4 6; Consume (CdSingle a); Jmp 6; Fork NoPeek 7 8; Jmp 9; Consume (CdSingle b); EndLoop 0; Accept].

  Lemma compile_nq: @compilation _ (rer_of nq_regex) (nopeeking _) nq_regex = nq_bytecode.
  Proof. auto. Qed.

  Lemma nullable_quant:
    lazydfa_match (rer_of nq_regex) nq_regex ab_input = Finished (Some (Input [] [b;a])).
  Proof. auto. Qed.