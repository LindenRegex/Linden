From Stdlib Require Import List Lia Bool.
Import ListNotations.
From Stdlib Require Import Relation_Definitions Relation_Operators Operators_Properties.

From Linden Require Import Regex Chars Groups Tree .
From Linden Require Import PikeSubset SeenSets.
From Linden Require Import Parameters BooleanSemantics Semantics.
From Warblre Require Import Base RegExpRecord.


Section LazyDFATree.
  Context {params: LindenParameters}.
  Context (rer: RegExpRecord).
  (* Context {disj: Disjoint rer}. *)
  Context {TS: TSeen params}.

  (* Global Opaque seentrees initial_seentrees add_seentrees inseen. *)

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

  (* Definition internal_tree: Type := (tree * LoopBool). "nfa state" *)
  Definition dfa_tree: Type := list tree.
  Definition intrees (l:list tree) (t:tree): bool :=
    List.existsb (fun x => tree_eqb x t) l.
  
  Lemma intrees_empty : forall t, intrees [] t = false. Proof. auto. Qed.
  Lemma intrees_self : forall t, intrees [t] t = true. Proof. intros; unfold intrees, tree_eqb. simpl. destruct (tree_eq_dec t t); auto. Qed.

  (* Local Hint Resolve intrees_empty : core. *)

  Definition dfa_tree_eq_dec : forall x y : dfa_tree, {x = y} + {x <> y}.
    Proof. decide equality. apply tree_eq_dec. Defined.

  Definition dfa_tree_hasmatch (t: dfa_tree) : bool :=
  List.existsb (fun '(tr) => match tr with | Match => true | _ => false end) t.

  (***** EPSILON *****)

  Inductive ldfa_eps_tree : Type :=
  | LDFA_EpsTree_Running (out: list tree) (workqueue: list tree)
  | LDFA_EpsTree_Done (out: list tree).

  Definition is_eps_break (curr: tree) : bool :=
  match curr with
  | Read _ _ | Mismatch | Match | ReadBackRef _ _ | LK _ _ _ | LKFail _ _ => true
  | _ => false
  end.

  Definition is_eps_skip (curr: tree) : bool :=
  match curr with
  | GroupAction _ t | Progress t | AnchorPass _ t => true
  | _ => false
  end.

  Definition eps_skip_next (curr:tree) : option tree :=
  match curr with
  | GroupAction _ t | Progress t | AnchorPass _ t => Some t
  | _ => None
  end.

  Lemma isskip_hasnext : 
    forall curr,
    is_eps_skip curr = true -> exists n, eps_skip_next curr = Some n.
  Proof. unfold is_eps_skip, eps_skip_next. destruct curr; intros; try congruence; eexists; eauto. Qed. 

  Inductive eps_tree_step: ldfa_eps_tree -> ldfa_eps_tree -> Prop :=
  | ets_final : forall out, (* return out when workqueue empty *)
    eps_tree_step (LDFA_EpsTree_Running out []) (LDFA_EpsTree_Done out) 
  | ets_seen : (* if curr is already in out, we skip it and work on the rest of the workqueue *)
    forall out curr tail 
    (SEEN: intrees out curr = true),
      eps_tree_step (LDFA_EpsTree_Running out (curr :: tail)) (LDFA_EpsTree_Running out (tail))
  | ets_break : (* break : we go back to the workqueue pop after inserting curr at the end *)
    forall out (curr: tree) (tail: dfa_tree) 
    (* (NOTSEEN: dfa_tree_contains out curr = false)  *)
    (ISBREAK: is_eps_break curr = true),
      eps_tree_step (LDFA_EpsTree_Running out (curr :: tail)) (LDFA_EpsTree_Running (out ++ [curr]) (tail))
  | ets_skip : (* we consider capture groups operations as nop and simply skip them *)
    forall out (curr: tree) (tail: dfa_tree) nextt
    (* (NOTSEEN: dfa_tree_contains out curr = false)  *)
    (ISSKIP: is_eps_skip curr = true)
    (SKIPNEXT: eps_skip_next curr = Some nextt),
      eps_tree_step (LDFA_EpsTree_Running out (curr :: tail)) (LDFA_EpsTree_Running (out ++ [curr]) (nextt :: tail))
  | ets_choice : (* we insert current in out, and head of workqueue is direct followup, but we also add the future explo at the tail *)
    forall out curr tail t1 t2
    (* (NOTSEEN: dfa_tree_contains out curr = false)  *)
    (ISCHOICE: curr = Choice t1 t2),
      eps_tree_step (LDFA_EpsTree_Running out (curr :: tail)) 
                    (LDFA_EpsTree_Running (out ++ [curr]) (t1 :: [t2] ++ tail))
  .

  (***** NEXT *****)

  Inductive ldfa_next_tree : Type :=
  | LDFA_NextTree_Running (next: dfa_tree) (current_trees: dfa_tree)
  | LDFA_NextTree_Done (next: dfa_tree) (found_match: bool).

  Definition is_next_skip (curr:tree) : bool :=
  match curr with
  | Read _ _ | Match (* | Mismatch | ReadBackRef _ _ | LK _ _ _ | LKFail _ _ *) => false
  | _ => true
  end.

  (* Definition is_next_kill (curr:tree) : bool :=
  match curr with
  | Mismatch | ReadBackRef _ _ | LK _ _ _ | LKFail _ _ => true
  | _ => false
  end. *)

  Inductive next_tree_step: ldfa_next_tree -> ldfa_next_tree -> Prop :=
  | nts_final : forall n,
    next_tree_step (LDFA_NextTree_Running n []) (LDFA_NextTree_Done n false)
  | nts_match : forall n tail,
    next_tree_step (LDFA_NextTree_Running n (Match :: tail)) (LDFA_NextTree_Done n true)
  | nts_read : forall n tail c nextt out
    (* have to pass current n as the "out" since it's shared between current threads, then new out has those previous n in it already *)
    (EPSI: clos_refl_trans_1n _ eps_tree_step (LDFA_EpsTree_Running n [nextt]) (LDFA_EpsTree_Done out)),
      next_tree_step (LDFA_NextTree_Running n ((Read c nextt) :: tail)) (LDFA_NextTree_Running out tail)
  | nts_skip : forall n curr tail
    (ISSKIP: is_next_skip curr = true),
      next_tree_step (LDFA_NextTree_Running n (curr :: tail)) (LDFA_NextTree_Running n tail).
  (* | nts_kill : forall n curr tail
    (ISKILL: is_next_kill curr = true),
    next_tree_step (LDFA_NextTree_Running n (curr :: tail)) (LDFA_NextTree_Done [] false). *)

  (***** MAIN *****)

  (* 
  (* current state & char -> next state & found_match *)
  Definition tree_trans_table: Type := list (dfa_tree * Character * dfa_tree * bool). 

  (* get next state if cached in table, given current state and what character we're reading *)
  Definition get_trans (table: tree_trans_table) (curr: dfa_tree) (char: Character) : option (dfa_tree * bool) :=
    option_map (fun '(_, _, s', fm) => (s', fm))
    (find (fun '(s, c, _, _) => 
      dec_eqb dfa_tree_eq_dec s curr
      && dec_eqb EqDec.eq_dec c char) table).

  Lemma empty_trans: 
    forall curr char, get_trans [] curr char = None.
  Proof. auto. Qed.

  Definition add_trans (table : tree_trans_table) (curr : dfa_tree) (char : Character)
    (next : dfa_tree) (found_match : bool) : tree_trans_table :=
      (curr, char, next, found_match) :: table. 
  *)

  Inductive ldfa_tree : Type :=
  | LDFATree (curr: dfa_tree) (inp: input) (*ttab: tree_trans_table*) (best: option input)
  | LDFATree_final (res:option input).

  Inductive ldfa_tree_step : ldfa_tree -> ldfa_tree -> Prop := 
  | ldfats_final_match : forall i curr (* ttab *) best
    (* if we're at the end of the input, we check if there was a match at the last char then return the best match *)
    (EOI: advance_input i forward = None)
    (HAS_MATCH: dfa_tree_hasmatch curr = true),
      ldfa_tree_step (LDFATree curr i (* ttab *) best) (LDFATree_final (Some i))
  | ldfats_final_nomatch : forall i curr (* ttab *) best
    (* if we're at the end of the input, we check if there was a match at the last char then return the best match *)
    (EOI: advance_input i forward = None)
    (NO_MATCH: dfa_tree_hasmatch curr = false),			
      ldfa_tree_step (LDFATree curr i (* ttab *) best) (LDFATree_final best)
  (* | ldfats_cached_match : forall curr i ttab best next next_i char (* if next state is cached and contains a match *)
    (NEXT_CHAR: next_char i = Some char)
    (CACHED_TRANS: get_trans ttab curr char = Some (next, true))
    (ADVANCE: advance_input i forward = Some next_i),
      ldfa_tree_step (LDFATree curr i ttab best) (LDFATree next next_i ttab (Some i)) (* update curr, inp, best *)
  | ldfats_cached_nomatch : forall curr i ttab best next next_i char (* if next state is cached and doesn't have a match *)
    (NEXT_CHAR: next_char i = Some char)
    (CACHED_TRANS: get_trans ttab curr char = Some (next, false))
    (ADVANCE: advance_input i forward = Some next_i),
      ldfa_tree_step (LDFATree curr i ttab best) (LDFATree next next_i ttab best) (* update curr, inp *) *)
  | ldfats_new_match : forall curr i (* ttab *) best next next_i char (* if next state isn't cached, we calc it and it has match *)
    (NEXT_CHAR: next_char i = Some char)
    (* (NOT_CACHED_TRANS: get_trans ttab curr char = None) *)
    (ADVANCE: advance_input i forward = Some next_i)
    (COMP_NEXT: clos_refl_trans_1n _ next_tree_step (LDFA_NextTree_Running [] curr) (LDFA_NextTree_Done next true)),
      (* let next_ttab := (add_trans ttab curr char next true) in *)
      ldfa_tree_step (LDFATree curr i (* ttab *) best) (LDFATree next next_i (* next_ttab *) (Some i)) (* update curr, inp, best, table *)
  | ldfats_new_nomatch : forall curr i (* ttab *) best next next_i char (* if next state isn't cached, we calc it and doesn't match *)
    (NEXT_CHAR: next_char i = Some char)
    (* (NOT_CACHED_TRANS: get_trans ttab curr char = None) *)
    (ADVANCE: advance_input i forward = Some next_i)
    (COMP_NEXT: clos_refl_trans_1n _ next_tree_step (LDFA_NextTree_Running [] curr) (LDFA_NextTree_Done next false)),
      (* let next_ttab := (add_trans ttab curr char next false) in *)
      ldfa_tree_step (LDFATree curr i (* ttab *) best) (LDFATree next next_i (* next_ttab *) best) (* update curr, inp, table *)
  .

  Definition ldfa_tree_initial (t:tree) (inp:input) (init_tree:ldfa_tree): Prop :=
    exists out, clos_refl_trans_1n _ (eps_tree_step) (LDFA_EpsTree_Running [] [t]) (LDFA_EpsTree_Done out) 
    /\ init_tree = LDFATree (out) (inp) (None).

End LazyDFATree.


(*****  EXAMPLE  *****)
From Linden Require Import Inst Semantics.Examples FunctionalSemantics.
From Warblre Require Import Inst.
Require Import Stdlib.Strings.Ascii Stdlib.Strings.String.
Open Scope string_scope. 

Section Example.
  Definition a : Character.type := $ "a".
  Definition b : Character.type := $ "b".
  Example a_char : regex := Regex.Character (CdSingle a).
  Example b_char : regex := Regex.Character (CdSingle b).

  (* regex (a|a)b *)
  Example ab_regex: regex :=
    Sequence
      (Disjunction(a_char)(a_char))
      (b_char).

  Example ab_input: input := Input [a;b] [].
  Example end_input: input := Input [] [b;a].

  (* regex (a*|a)b on string "ab" *)
  Example paper_tree: tree :=
    GroupAction (Open 1) (
        Choice
          (Choice (
              GroupAction (Reset []) (Read a (Progress (
                                                  Choice (GroupAction (Reset []) Mismatch)
                                                    (GroupAction (Close 1) (Read b Match)))
                ))
            ) (GroupAction (Close 1) Mismatch))
          (Read a (GroupAction (Close 1) (Read b Match)))).

  (* Compute (compute_tree (rer_of ab_regex) ([Areg ab_regex]) (ab_input) (GroupMap.empty) (forward) (40)). *)

  Example ab_tree: tree :=
    (Choice (Read a (Read b Match)) (Read a (Read b Match))).

  Ltac solv:=
    match goal with
    | H: intrees [] ?t = true |- _ => pose proof (intrees_empty t); congruence
    | H: context[if ?c then _ else _] |- _ => destruct c eqn:?h
    | _ => unfold is_eps_break, is_eps_skip, intrees, tree_eqb in *; simpl in *; try congruence; auto
    end.

  (* a done state can't eps-step to anything *)
  Lemma eps_done_terminal : forall out s,
    ~ eps_tree_step (LDFA_EpsTree_Done out) s.
  Proof. intros out s H. inversion H. Qed.

  (* a done state can only eps-star to itself *)
  Lemma rtc_eps_done : forall out next,
    clos_refl_trans_1n _ (eps_tree_step) (LDFA_EpsTree_Done out) next ->
      next = LDFA_EpsTree_Done out.
  Proof.
    intros.
    remember (LDFA_EpsTree_Done out) as out_state.
    induction (H); subst; auto.
    pose proof (eps_done_terminal _ _ H0) as Hdone. 
    contradiction.
  Qed.

  Theorem test:
    forall init_tree, 
    ldfa_tree_initial ab_tree ab_input init_tree ->
    clos_refl_trans_1n _ ldfa_tree_step (init_tree) (LDFATree_final (Some end_input)).
  Proof.
    unfold ldfa_tree_initial, ab_tree, ab_input.
    intros init_tree [outinit [EPS_INIT H_INIT]]; subst.
    inversion_clear EPS_INIT; subst.
    inversion H; subst; repeat solv.
    inversion ISCHOICE; subst; clear ISCHOICE H; simpl in *.
    inversion_clear H0; subst. 
    inversion H; subst; repeat solv; clear ISBREAK H.
    inversion_clear H1; subst.
    inversion H; subst; try solve [repeat solv]; [clear H SEEN | clear H ISBREAK];
    inversion_clear H0; subst; inversion H; subst; eapply rtc_eps_done in H1; inversion_clear H1; subst; clear H outinit.
    - (* case where we skip it *) 
      econstructor.
      {
        apply ldfats_new_nomatch with (char:=a); simpl; auto.
        econstructor; econstructor; eauto.
        econstructor; econstructor.
        eapply ets_break; eauto.
        econstructor; econstructor.
        simpl.
        econstructor; econstructor.
      }
      econstructor.
      {
        apply ldfats_new_nomatch with (char:=b); simpl; auto.
        econstructor; econstructor; eauto; econstructor.
        eapply ets_break; eauto.
        econstructor; econstructor.
      }
      simpl; econstructor; econstructor; auto.
    - (* case where we take it again *) 
      econstructor.
      {
        apply ldfats_new_nomatch with (char:=a); simpl; auto.
        econstructor; econstructor; eauto.
        econstructor; econstructor.
        eapply ets_break; eauto.
        econstructor; econstructor.
        simpl.
        econstructor; econstructor.
        econstructor; econstructor. 
        apply intrees_self.
        all: econstructor.
      }
      econstructor.
      {
        apply ldfats_new_nomatch with (char:=b); simpl; auto.
        econstructor; econstructor; eauto; econstructor.
        eapply ets_break; eauto.
        econstructor; econstructor.
      }
      simpl; econstructor; econstructor; auto.
  Qed. 

End Example.