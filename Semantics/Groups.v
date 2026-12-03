(* Defining Capture Group Registers *)
(* Keeping an index of when a group was opened and closed *)

From Stdlib Require Import List Lia.
Import ListNotations.
From Stdlib Require Import MSetList OrdersAlt PeanoNat FMapList.

From Linden Require Import Chars.
From Warblre Require Import Typeclasses.

(** * Group Manipulation  *)

Module GroupId <: OrderedTypeWithLeibniz.
  Include Nat.
  Lemma eq_leibniz : forall x y, Nat.eq x y -> x = y. Proof. trivial. Qed.
End GroupId.

Definition group_id : Type := GroupId.t.

(** ** Group Sets *)

Definition group_set : Type := list group_id.

(** ** Group actions *)
(* The possible operations done on group maps during matching *)
Inductive groupaction : Type :=
| Open (g: group_id)
| Close (g: group_id)
| Reset (gl: group_set)
.

(** ** Group Maps *)

From Linden Require CanonicalMaps.

Module MapS <: CanonicalMaps.S.
    Module GroupId' <: CanonicalMaps.OrderedTypeWithIrrelevance.
      Module OT := OrdersAlt.Backport_OT GroupId.
      Include OT.
      Lemma eq_leibniz : forall x y, OT.eq x y -> x = y.
      Proof. intros; assumption. Qed.
      Instance InvDec_lt: forall a0 a1, CanonicalMaps.ProofIrrelevance.InvDec (OT.lt a0 a1).
      Proof. intros. apply CanonicalMaps.ProofIrrelevance.InvDec_lt. Qed.
    End GroupId'.
    Include CanonicalMaps.Make GroupId'.
  End MapS.

Module Facts := FMapFacts.Facts MapS.


(* Partial maps from group ids to capture ranges *)
Module GroupMap.

  (* Capture groups are represented by their range in the matched string. *)
  (* The start and end indices are inclusive and exclusive respectively. *)
  (* A group is considered open when it has no end index, and closed o.w. *)
  Record range : Type := Range { startIdx : nat; endIdx : option nat }.
  Instance range_EqDec : EqDec.type range := { eq_dec := ltac:(repeat decide equality) }.


  Definition t := MapS.t range.

  Definition empty : t := MapS.empty range.

  Definition find : group_id -> t -> option range := MapS.find (elt := range).

  Definition add: group_id -> range -> t -> t := MapS.add (elt := range).

  Section ops.
    Variable currIdx : nat. (* The current index in the string being matched *)

    Definition open (gid : group_id) : t -> t :=
      MapS.add gid (Range currIdx None).

    (* Assumes, but does not check, the g is associated to an open range *)
    Definition close (gid : group_id) (gm : t) : t :=
      match find gid gm with
      | Some (Range startIdx _) =>
          if startIdx <=? currIdx then
            MapS.add gid (Range startIdx (Some currIdx)) gm
          else
            MapS.add gid (Range currIdx (Some startIdx)) gm
      | None => gm
      end.

    Definition reset : group_set -> t -> t :=
      List.fold_left (fun s gid => MapS.remove gid s).

    Definition update (op : groupaction) : t -> t :=
      match op with
      | Open g => open g
      | Close g => close g
      | Reset gs => reset gs
      end.
  End ops.

  Definition eqb: t -> t -> bool :=
    MapS.equal EqDec.eqb.

  Lemma eqb_eq t0 t1: eqb t0 t1 = true <-> t0 = t1.
  Proof. apply MapS.equal_eq, EqDec.inversion_true. Qed.

  #[refine] Instance EqDec_t: EqDec t :=
    { eq_dec t1 t2 := match eqb t1 t2 as b return eqb t1 t2 = b -> _ with
                     | true => fun Heq => left _
                     | false => fun Hneq => right _
                     end eq_refl }.
  Proof.
    - apply eqb_eq; assumption.
    - rewrite <- eqb_eq. congruence.
  Qed.

  (* MapsTo, In *)
  Definition MapsTo := MapS.MapsTo (elt := range).
  Definition In := MapS.In (elt := range).
End GroupMap.

Definition group_map : Type := GroupMap.t.


 Definition map_opt {A B} (f : A -> B) l := match l with 
    | None => None
    | Some l => Some (List.map f l) 
    end.

  Definition cons_opt {A} (x:A) l := match l with 
    | Some (q) => Some (x::q) 
    | _ => None 
  end.


(** ** Group Maps with history *)

Module GroupHistory.

  Inductive simpleacts := _Open (idx: nat) (gid: group_id) | _Close (idx: nat) (gid : group_id) | _Reset (idx: nat) (gidl: group_set).

  Definition hst := list simpleacts.

  Instance hst_EqDec : EqDec.type hst := {eq_dec := ltac:(repeat decide equality)}.

  Definition t := hst.

  Definition empty : t := [].

  Section ops.
    Variable currIdx : nat. (* The current index in the string being matched *)

    Definition open (gid: group_id) (gh:t) : t :=
      (_Open currIdx gid)::gh.

    Definition close (gid : group_id) (gh : t) : t :=
      (_Close currIdx gid)::gh.

    Definition reset (gidl : group_set) (gh:t) : t :=
      (_Reset currIdx gidl)::gh.

    Definition update (op : groupaction) : t -> t :=
      match op with
      | Open g => open g
      | Close g => close g
      | Reset gs => reset gs
      end.
  End ops.

  Definition eqb: t -> t -> bool :=
    EqDec.eqb.

  (** Translation functions. *)

  (** From history to groupmaps:  *)
  Fixpoint hst_erase (l: t) : group_map := match l with 
    | [] => GroupMap.empty 
    | (_Open idx gid)::q => GroupMap.open idx gid (hst_erase q)
    | (_Close idx gid)::q => GroupMap.close idx gid (hst_erase q)
    | (_Reset idx gidl)::q => GroupMap.reset gidl (hst_erase q) 
  end.

 
  Fixpoint splitter (gid:group_id) (inside:bool) (gm: group_map) (l:t) : option (list (nat * group_map)) := 
    match l with 
      | [] => Some []
      | x::q => match x with 
                      | _Open idx gid'=> if inside then 
                                if gid =? gid' then 
                                  None 
                                else 
                                  splitter gid  true (GroupMap.open idx gid' gm) q
                               else 
                                if gid =? gid' then 
                                  splitter gid  true (GroupMap.open idx gid' gm) q
                                else 
                                  splitter gid  false gm q 
                      | _Close idx gid' => if inside then 
                                  if gid =? gid' then 
                                    cons_opt (idx,GroupMap.close idx gid' gm) (splitter gid false GroupMap.empty q)
                                  else 
                                    splitter gid  true (GroupMap.close idx gid' gm) q
                                else 
                                  if gid =? gid' then 
                                    None 
                                  else 
                                    splitter gid  false GroupMap.empty q 
                        | _Reset idx gidl => if inside then splitter gid inside (GroupMap.reset gidl gm) q
                                else splitter gid inside gm q
        (* TODO : are there interactions with the reset ?? *)
        end
    end
  .


  (** the history of a given group *)
  Definition g_hst (gid: group_id) (l:t) : option (list (nat * group_map)) := 
    splitter gid false GroupMap.empty l.


End GroupHistory.

Definition group_hst : Type := GroupHistory.t.

Definition hst_erase : group_hst -> group_map := 
    GroupHistory.hst_erase.

Lemma hst_erase_close : forall i gid gm gmh,
gm = hst_erase gmh -> 
GroupMap.close i gid gm = hst_erase (GroupHistory.close i gid gmh).
Proof.
intros;now subst.
Qed.

Lemma hst_erase_reset: forall gidl gm i gmh,
gm = hst_erase gmh -> 
GroupMap.reset gidl gm = hst_erase (GroupHistory.reset i gidl gmh).
Proof.
  intros. now subst.
Qed.

Lemma hst_erase_open: forall i gid gm gmh,
  gm = hst_erase gmh -> 
  GroupMap.open i gid gm = hst_erase (GroupHistory.open i gid gmh).
Proof.
  intros.
  now subst.
Qed.

Definition extract_groups : group_hst -> option( list (nat * group_map)) := GroupHistory.g_hst 0.