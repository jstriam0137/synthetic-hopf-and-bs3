From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace HomotopyGroup.
Require Import OrbitDimension.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** Vanishing of ordinary reduced cohomology, expressed using
    representatives into Eilenberg--Mac Lane spaces. *)
Definition reduced_classes_vanish (n : nat) (X : pType) :=
  forall (A : AbGroup) (f : X -> K(A,n)), merely (forall x, f (point X) = f x).

Definition cohomology_connectivity_step `{Univalence} (n : nat) (X : pType)
  (c : IsConnected (Tr (S n)) X) (v : reduced_classes_vanish (S (S n)) X) :
  IsConnected (Tr (S (S n))) X.
Proof.
  pose (Y := pTr (S (S n)) X).
  pose (G := Build_AbGroup (Pi (S (S n)) Y) (commutative_pi n Y)).
  pose (e := @pequiv_em_connected_truncated _ Y (S n)
    (@isconnected_trunc X (S n) (S (S n)) c) (istrunc_truncation _ _)).
  pose (f := fun x : X => e^-1 (tr x)).
  pose proof (v G f) as k. strip_truncations.
  refine (Build_Contr _ (tr (point X)) _).
  snapply Trunc_ind.
  - intro y. exact _.
  - intro x. exact (equiv_inj (pointed_equiv_equiv e)^-1%equiv (k x)).
Defined.

Definition cohomology_five_connected `{Univalence} (X : pType)
  (sc : IsConnected (Tr 1) X) (v2 : reduced_classes_vanish 2 X)
  (v3 : reduced_classes_vanish 3 X) (v4 : reduced_classes_vanish 4 X)
  (v5 : reduced_classes_vanish 5 X) : IsConnected (Tr 5) X :=
  cohomology_connectivity_step 3 X
   (cohomology_connectivity_step 2 X (cohomology_connectivity_step 1 X
      (cohomology_connectivity_step 0 X sc v2) v3) v4) v5.

Definition finite_cohomology_contraction `{Univalence} (X : pType)
  (d : dimension_at_most 5 X) (sc : IsConnected (Tr 1) X)
  (v2 : reduced_classes_vanish 2 X) (v3 : reduced_classes_vanish 3 X)
  (v4 : reduced_classes_vanish 4 X) (v5 : reduced_classes_vanish 5 X) : Contr X :=
  contract_from_dimension 5 X (point X) d (cohomology_five_connected X sc v2 v3 v4 v5).

(** The two Mayer--Vietoris tests in representative form. Compatible
    restrictions must both be null, and a loop-valued map on the
    intersection must split as the difference of two restrictions. *)
Section MayerVietoris.
Context `{Univalence} {O L W : Type} (l : O -> L) (r : O -> W) (a : O) (Z : Type).
Definition null_overlap_restrictions :=
  forall (f : L -> Z) (g : W -> Z), merely (f o l == g o r) ->
    merely (prod (forall x, f (l a) = f x) (forall y, g (r a) = g y)).
Definition loop_restrictions_surject :=
  forall z : Z, forall k : O -> z=z, merely
    {u : L -> z=z & {v : W -> z=z & forall x, k x = (u (l x))^ @ v (r x)}}.

Local Definition match_paths {z b c : Z} (u v : z=z) (p : z=b) (s : b=c) (q : z=c)
  (m : (p@s)@q^=u^@v) : s^ @ (u@p)^ = (v@q)^.
Proof.
  apply (equiv_inj (equiv_path_inverse c z)). change ((s^ @ (u@p)^)^ = ((v@q)^)^).
  rewrite inv_pp, !inv_V.
  rewrite <- concat_p_pp. apply moveR_Mp. rewrite concat_p_pp. apply moveL_pM. exact m.
Defined.

Definition mayer_vietoris_null (restriction : null_overlap_restrictions)
  (difference : loop_restrictions_surject) (f : Pushout l r -> Z) :
  merely (forall x, f (pushl (l a)) = f x).
Proof.
  pose (left := f o pushl' l r). pose (right := f o pushr' l r).
  pose (cross := fun x => ap f (pglue' l r x)).
  pose proof (restriction left right (tr cross)) as k. strip_truncations.
  destruct k as [p q']. pose (q := fun w => cross a @ q' w).
  pose (residue := fun x => (p (l x) @ cross x) @ (q (r x))^).
  pose proof (difference _ residue) as m. strip_truncations. destruct m as [u [v h]].
  apply tr. intro x. symmetry. revert x.
  refine (Pushout_ind _ (fun t => (u t @ p t)^) (fun w => (v w @ q w)^) _).
  intro t. rewrite transport_paths_Fl. exact (match_paths _ _ _ _ _ (h t)).
Defined.
End MayerVietoris.

Section PushoutTest.
Context `{Univalence} {O L W : Type} (l : O -> L) (r : O -> W) (a : O).
Local Definition glue_pointed := [Pushout l r, pushl' l r (l a)].
Definition pushout_cohomology_test (n : nat) := forall A : AbGroup,
  (null_overlap_restrictions l r a K(A,n) * loop_restrictions_surject l r K(A,n))%type.
Definition vanishing_on_pushout (n : nat) (v : pushout_cohomology_test n) : reduced_classes_vanish n glue_pointed :=
  fun A f => mayer_vietoris_null l r a K(A,n) (fst (v A)) (snd (v A)) f.
Definition contraction_from_restrictions (d : dimension_at_most 5 (Pushout l r))
  (sc : IsConnected (Tr 1) (Pushout l r)) (v2 : pushout_cohomology_test 2)
  (v3 : pushout_cohomology_test 3) (v4 : pushout_cohomology_test 4) (v5 : pushout_cohomology_test 5) :
  Contr (Pushout l r) := finite_cohomology_contraction glue_pointed d sc
    (vanishing_on_pushout 2 v2) (vanishing_on_pushout 3 v3) (vanishing_on_pushout 4 v4) (vanishing_on_pushout 5 v5).
End PushoutTest.
