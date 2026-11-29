From HoTT Require Import Basics Types HSet Pointed Truncations Colimits.Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitDimension OrbitCohomology.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition dimension_null_at `{Univalence} (n:nat) {X Y:Type} (d:dimension_at_most n X)
  (c:IsConnected (Tr (section_threshold n).+1) Y) (x:X)(f:X->Y) : merely (forall y,f x=f y) :=
  d (fun y=>f x=f y) (fun y=>@isconnected_paths _ (section_threshold n) Y c (f x) (f y)).

Section DoublePushout.
Context `{Univalence} {J U V L W:Type} (u:J->U)(v:J->V)(j:J)
  (l:Pushout u v->L)(r:Pushout u v->W)(base:Pushout u v)
  (du:dimension_at_most 3 U)(dv:dimension_at_most 3 V)
  (dl:dimension_at_most 2 L)(dw:dimension_at_most 3 W).
Local Definition null_legs (Z:Type)(conn:IsConnected (Tr 3) Z) : null_overlap_restrictions l r base Z.
Proof.
  intros f g _. pose proof (dimension_null_at 2 dl (@isconnected_pred 2 _ conn) (l base) f) as a.
  pose proof (dimension_null_at 3 dw conn (r base) g) as b. strip_truncations. exact (tr (a,b)).
Defined.
(** In the final degree, the entire outer test follows from surjectivity
    of one difference of restrictions on the three-dimensional overlap. *)
Definition fifth_from_third_difference
  (sur:forall (A:AbGroup)(z:K(A,5)),loop_restrictions_surject u v (z=z)) :
  pushout_cohomology_test l r base 5.
Proof.
  intro A. pose (conn:=isconnected_em (G:=A) 4).
  split.
  - apply null_legs. exact (@isconnected_pred 3 _ conn).
  - intros z k.
    pose (loops_conn:=@isconnected_paths _ 3 _ conn z z).
    assert (zero:null_overlap_restrictions u v j (z=z)).
    { intros f g _. pose proof (dimension_null_at 3 du loops_conn (u j) f) as a.
      pose proof (dimension_null_at 3 dv loops_conn (v j) g) as b. strip_truncations. exact (tr (a,b)). }
    pose proof (mayer_vietoris_null u v j (z=z) zero (sur A z) k) as s. strip_truncations.
    apply tr. exists (fun _=>1),(fun _=>k (pushl (u j))). intro x.
    exact ((s x)^ @ (concat_1p _)^).
Defined.
Definition fourth_from_third_extension
  (ext:forall (A:AbGroup), loop_restrictions_surject l r K(A,4)) :
  pushout_cohomology_test l r base 4 :=
  fun A=>(null_legs K(A,4) (isconnected_em 3),ext A).
End DoublePushout.
