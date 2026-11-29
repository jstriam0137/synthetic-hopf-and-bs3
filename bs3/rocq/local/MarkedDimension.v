From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import OrbitDimension ProjectivePlane.
Require OctahedralFrames RotationTorsors OctahedralOrbits.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

(** The finite marking covers preserve the homotopy dimension of the
    space they cover. This uses finite choice only. *)
Local Definition connected_finite_tuple `{Univalence} (n : trunc_index) (k : nat) :
  forall (P : Fin k -> Type), (forall i, IsConnected (Tr n) (P i)) ->
    IsConnected (Tr n) (forall i, P i).
Proof.
  induction k as [|k ih]; intros P c.
  - apply isconnected_contr. srapply Build_Contr.
    + intros [].
    + intros f. apply path_forall. intros [].
  - apply (isconnected_equiv' (Tr n) _ (equiv_sum_ind P)).
    apply (isconnected_equiv' (Tr n) _ (equiv_sigma_prod0 _ _)).
    apply isconnected_sigma.
    + apply ih. exact (fun i => c (inl i)).
    + intro f. apply (isconnected_equiv' (Tr n) _ (Build_Equiv _ _ (@Unit_ind (fun u => P (inr u)))
        (isequiv_unit_ind (fun u => P (inr u))))).
      exact (c (inr tt)).
Defined.
Definition finite_sections_connected `{Univalence} {I : Type} `{Finite I} (n : trunc_index)
  (P : I -> Type) (c : forall i, IsConnected (Tr n) (P i)) : IsConnected (Tr n) (forall i, P i).
Proof.
  pose proof (merely_equiv_fin I) as k. strip_truncations.
  exact (transport (fun J => forall Q : J -> Type,
    (forall j, IsConnected (Tr n) (Q j)) -> IsConnected (Tr n) (forall j, Q j))
    (path_universe_uncurried k)^ (connected_finite_tuple n (fcard I)) P c).
Defined.

Definition dimension_finite_cover `{Univalence} (n : nat) {X : Type} (P : X -> Type)
  (finite : forall x, Finite (P x)) (d : dimension_at_most n X) : dimension_at_most n (sig P).
Proof.
  intros Q c. apply (Trunc_functor (-1) (fun (s : forall x y, Q (x;y)) z => s z.1 z.2)).
  apply d. intro x. exact (@finite_sections_connected _ _ (finite x) (section_threshold n) _ (fun y => c (x;y))).
Defined.

Module MarkedDimension.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Local Definition bool_fin : Finite Bool.
Proof.
  refine (Build_Finite Bool 2 (tr _)). snapply equiv_adjointify.
  - intros [|]; [exact (inr tt)|exact (inl (inr tt))].
  - intros [[[]|[]]|[]]; [exact false|exact true].
  - intros [[[]|[]]|[]]; reflexivity.
  - intros []; reflexivity.
Defined.
Local Instance axes_finite `{Funext} (T : R.base) : Finite (R.axes T).
Proof. destruct T as [T p]. strip_truncations. destruct p. exact (finite_equiv' _ R.axes_at_origin^-1%equiv _). Defined.
Local Instance diagonals_finite `{Funext} (T : R.base) : Finite (M.diagonals T).
Proof.
  destruct T as [T p]. strip_truncations. destruct p.
  apply (finite_equiv' _ M.diagonals_at_origin^-1%equiv).
  exact (@finite_prod Bool Bool bool_fin bool_fin).
Defined.

Section Bound.
Context `{Univalence} (d : dimension_at_most 3 W.octahedral_frames).
Definition overlap_dimension : dimension_at_most 4 W.marked_overlap.
Proof.
  apply (dimension_pushout 3).
  - apply (dimension_finite_cover 3 _ _ d).
  - apply dimension_succ. apply (dimension_finite_cover 3 _ _ d).
  - apply dimension_succ. apply (dimension_finite_cover 3 _ _ d).
Defined.
Definition pushout_dimension (l : W.marked_overlap -> real_projective_plane) :
  dimension_at_most 5 (Pushout l W.forget_marks).
Proof.
  apply (dimension_pushout 4); [exact overlap_dimension | | exact (dimension_succ 4 _ (dimension_succ 3 _ d))].
  exact (dimension_succ 4 _ (dimension_succ 3 _ (dimension_succ 2 _ dimension_plane))).
Defined.
End Bound.

End MarkedDimension.
