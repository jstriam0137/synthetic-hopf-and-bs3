(** An integral Thom representative for a spherical family over a simply
    connected pointed base.  Only the fibre over the basepoint is charted.
    The carrier of orientations is a set of actual pointed maps. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations
  Colimits.Pushout Spaces.Spheres Homotopy.Suspension Homotopy.EMSpace
  Spaces.Int Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
Require Import ThomCup.

Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Definition fibre_representatives (Y : pType) (F : Type) :=
  ([Susp F, North] ->* Y).

Section Orient.
  Context `{Univalence} (k : nat).
  Local Notation KZ := K(abgroup_Z, S k).
  Definition standard_fibre_coordinates : fibre_representatives KZ (Sphere@{Set} k) <~> Int :=
    (pequiv_loops_em_g abgroup_Z (S k))^-1%equiv oE
    pmap_from_psphere_iterated_loops (S k) KZ.

  Definition charted_fibre_coordinates {F : Type} (e : F <~> Sphere@{Set} k)
    : fibre_representatives KZ F <~> Int.
  Proof.
    refine (standard_fibre_coordinates oE _).
    exact (equiv_path _ _ (ap (fibre_representatives KZ) (path_universe_uncurried e))).
  Defined.

  Context (B : pType) (P : B -> Type)
    (spherical : forall b, merely (P b <~> Sphere@{Set} k))
    (north_chart : P (point B) <~> Sphere@{Set} k)
    (simply_connected : IsConnected (Tr 1) B).

  Definition fibre_orientations_are_sets (b : B)
    : IsHSet (fibre_representatives KZ (P b)).
  Proof.
    refine (Trunc_rec _ (spherical b)). intro e.
    exact (istrunc_equiv_istrunc _ (charted_fibre_coordinates e)^-1%equiv).
  Defined.

  Definition orient_from_standard (alpha : fibre_representatives KZ (Sphere@{Set} k))
    : forall b, fibre_representatives KZ (P b) :=
    @conn_point_elim _ 0 B simply_connected _ fibre_orientations_are_sets
      (transport (fibre_representatives KZ) (path_universe_uncurried north_chart^-1%equiv) alpha).

  Definition orient_from_standard_base (alpha : fibre_representatives KZ (Sphere@{Set} k))
    : orient_from_standard alpha (point B) =
      transport (fibre_representatives KZ) (path_universe_uncurried north_chart^-1%equiv) alpha :=
    @conn_point_elim_comp _ 0 B simply_connected _ fibre_orientations_are_sets
      (transport (fibre_representatives KZ) (path_universe_uncurried north_chart^-1%equiv) alpha).

  Definition sphere_bundle_orientation : forall b, fibre_representatives KZ (P b) :=
    @conn_point_elim _ 0 B simply_connected _ fibre_orientations_are_sets
      ((charted_fibre_coordinates north_chart)^-1 1%int).

  Definition sphere_bundle_orientation_base :
    charted_fibre_coordinates north_chart (sphere_bundle_orientation (point B)) = 1%int.
  Proof.
    refine (ap (charted_fibre_coordinates north_chart) _ @ eisretr _ _).
    exact (@conn_point_elim_comp _ 0 B simply_connected _ fibre_orientations_are_sets _).
  Defined.
End Orient.

(** The map on the base uses the south pole of every fibre suspension. The
    meridian at the canonical element in the homotopy fibre gives the glue. *)
Definition assemble_thom_representative {A B : Type} {Y : pType} (p : A -> B)
  (u : forall b, fibre_representatives Y (hfiber p b)) : cone_pointed p ->* Y.
Proof.
  refine (Build_pMap (Pushout_rec Y (fun _ => point Y)
    (fun b => u b South) _) 1).
  intro a. exact ((point_eq (u (p a)))^ @ ap (u (p a)) (merid (a;1))).
Defined.

Definition integral_thom_representative `{Univalence} (k : nat) {A : Type}
  (B : pType) (p : A -> B)
  (spherical : forall b, merely (hfiber p b <~> Sphere@{Set} k))
  (north_chart : hfiber p (point B) <~> Sphere@{Set} k)
  (connected_base : IsConnected (Tr 1) B)
  : cone_pointed p ->* K(abgroup_Z, S k) :=
  assemble_thom_representative p
    (sphere_bundle_orientation k B (hfiber p) spherical north_chart connected_base).
