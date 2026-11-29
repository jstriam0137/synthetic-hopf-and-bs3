From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Cubical Require Import DPath.
Local Open Scope path_scope.
Local Open Scope mc_mult_scope.
Local Unset Universe Minimization ToSet.

(** A degree-two class on BG vanishes precisely when its pullback of
    the path fibration has a multiplicative lift of the finite group G.
    The witnesses are indexed only by the elements and pairs of G. *)
Module SecondClassSections.
Section Lifts.
Context `{Funext} (G:Group) (Z:Type) (hz:IsTrunc 2 Z) (f:ClassifyingSpace G -> Z).
Local Notation b := (@bbase G).
Definition fiber (x:ClassifyingSpace G) := f b=f x.
Definition total := sig fiber.
Local Instance total_groupoid : IsTrunc 1 total :=
  @istrunc_sigma _ fiber 1 _ (fun x=>@istrunc_paths Z 1 hz _ _).
Definition anchor (q:f b=f b) : total := (b;q).
Definition lift_system (q:f b=f b) :=
  {u: G->anchor q=anchor q &
    prod (forall x,ap pr1 (u x)=bloop x)
      (forall x y:G, u(x*y)=u x @ u y)}.
Definition sections_to_lifts (p:forall x,f b=f x) : lift_system (p b).
Proof.
  pose (s:=fun x=> (x;p x) : total).
  exists (fun g=>ap s (bloop g)). split.
  - intro x. exact ((ap_compose s pr1 (bloop x))^ @ ap_idmap _).
  - intros x y. exact (ap (ap s) (bloop_pp x y) @ ap_pp s _ _).
Defined.
Definition lifts_to_sections (q:f b=f b)(u:lift_system q) : forall x,f b=f x.
Proof.
  pose (lift:=ClassifyingSpace_rec total (anchor q) u.1 (snd u.2)).
  assert (proj:forall x,pr1(lift x)=x).
  { snapply ClassifyingSpace_ind_hset. 1: exact _. 1: reflexivity.
    intro g. apply dp_paths_FFlr.
    rewrite (ClassifyingSpace_rec_beta_bloop total (anchor q) u.1 (snd u.2) g),
      (fst u.2 g), concat_p1. apply concat_Vp. }
  intro x. exact ((lift x).2 @ ap f (proj x)).
Defined.
Definition finite_null_test :
  merely (forall x,f b=f x) <~> merely {q:f b=f b & lift_system q}.
Proof.
  apply equiv_iff_hprop.
  - apply Trunc_functor. intro h. exact (h b;sections_to_lifts h).
  - apply Trunc_functor. intros [q u]. exact (lifts_to_sections q u).
Defined.
End Lifts.
End SecondClassSections.
