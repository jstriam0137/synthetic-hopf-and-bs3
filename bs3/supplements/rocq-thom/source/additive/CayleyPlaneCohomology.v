(** Additive integral cohomology on the published BS³ Cayley plane itself.
    Pointed sphere equivalences put its attaching map in the small coordinates
    of the uniform manuscript. Pushout functoriality recovers its native plane. *)
From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout
  Spaces.Spheres Spaces.Int Homotopy.Cofiber Homotopy.HomotopyGroup Homotopy.EMSpace
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From HoTT.Axioms Require Import Univalence.
From SupplementCohomology Require Import SphericalAttachmentCohomology.
Require QuaternionicConsequences SphereUniverses.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Section Coordinates.
  Context {A B C D : pType} (e : A <~>* C) (g : B <~>* D) (f : C -> D).
  Let h := fun x : A => g^-1 (f (e x)).

  Definition cofiber_coordinates :
    [Pushout (const_tt A) h, pushr (point B)] <~>* [Cofiber f, cofib f (point D)].
  Proof.
    snapply Build_pEquiv'.
    - refine (pushout_sym oE equiv_pushout e (equiv_idmap Unit) g
        (fun _ => idpath) (fun x => eisretr g (f (e x)))).
    - exact (ap (cofib f) (point_eq g)).
  Defined.
End Coordinates.

Definition integral_group_precompose@{u v w w' +} {X : pType@{u}} {Y : pType@{v}}
  (e : X <~>* Y) (n : nat) :
  GroupIsomorphism (integral_group@{v w v} n Y) (integral_group@{u w' u} n X).
Proof.
  pose (E := equiv_precompose' (C:=K(abgroup_Z, S n)) e).
  pose (f := fun _ : Y => point K(abgroup_Z, S n)).
  snapply Build_GroupIsomorphism'.
  - exact (Trunc_functor_equiv 0 (equiv_ap' E f f)).
  - intros x y. strip_truncations.
    exact (ap tr (ap_pp E x y)).
Defined.

Local Notation P := QuaternionicConsequences.QuaternionicConsequences.cayley_plane.
Local Notation f := QuaternionicConsequences.QuaternionicConsequences.octonionic_projection.
Local Opaque SyntheticS3Delooping.SyntheticS3Delooping.BS3
  SyntheticS3Delooping.SyntheticS3Delooping.loop_BS3
  SyntheticS3Delooping.SyntheticS3Delooping.BS3_connected.

Definition small_projection : psphere@{Set} 15 -> psphere@{Set} 8 :=
  fun x => (SphereUniverses.SphereUniverses.resize 8)^-1
    (f (SphereUniverses.SphereUniverses.resize 15 x)).

Definition plane_coordinates : pEquiv@{Set _} (based_attachment small_projection) P :=
  cofiber_coordinates (SphereUniverses.SphereUniverses.resize 15)
    (SphereUniverses.SphereUniverses.resize 8) f.

Definition cayley_cohomology (n : nat) : Group := integral_group n P.
Definition in_small_coordinates n :
  GroupIsomorphism (cayley_cohomology n) (integral_group@{Set _ Set} n (based_attachment small_projection)) :=
  grp_iso_inverse (integral_group_precompose plane_coordinates^-1* n).

Definition cayley_degree_zero : GroupIsomorphism (cayley_cohomology 0) abgroup_Z :=
  grp_iso_compose (degree0 small_projection) (in_small_coordinates 0).
Definition cayley_degree_eight : GroupIsomorphism (cayley_cohomology 8) abgroup_Z :=
  grp_iso_compose (degree8 small_projection) (in_small_coordinates 8).
Definition cayley_degree_sixteen : GroupIsomorphism (cayley_cohomology 16) abgroup_Z :=
  grp_iso_compose (degree16 small_projection) (in_small_coordinates 16).
Definition cayley_other_degrees (k : nat) (skip8 : 8%nat = S k -> Empty)
  (skip16 : 16%nat = S k -> Empty) : Contr (cayley_cohomology (S k)) :=
  @contr_equiv' _ _ (Build_Equiv _ _ (grp_iso_inverse (in_small_coordinates (S k))) _)
    (positive_off small_projection k skip8 skip16).

Definition cayley_eight_generator := integer_basis cayley_degree_eight.
Definition cayley_sixteen_generator := integer_basis cayley_degree_sixteen.
Definition cayley_eight_generates : IsEquiv (grp_pow cayley_eight_generator) :=
  basis_generates cayley_degree_eight.
Definition cayley_sixteen_generates : IsEquiv (grp_pow cayley_sixteen_generator) :=
  basis_generates cayley_degree_sixteen.
