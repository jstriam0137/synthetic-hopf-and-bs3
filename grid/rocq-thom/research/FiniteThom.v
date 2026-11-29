(** Integral Thom classes and their squares for the published projections. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Spaces.Nat.Core
  Spaces.Int HFiber Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z
  Homotopy.EMSpace Colimits.Pushout.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Spheres.Hopf.
Require Import ThomCup ThomOrientation ThomIsomorphism.
From HopfResearch Require Import IntegralCup.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Section Formulas.
  Context `{Univalence}.
  Local Notation ZK n := (EilenbergMacLane abgroup_Z n).

  Definition cup_trunc_index (q i : nat) :
    (nat_to_trunc_index q +2+ nat_to_trunc_index i)%trunc =
    nat_to_trunc_index (q + i.+2).
  Proof.
    induction q.
    - reflexivity.
    - exact (ap trunc_S IHq).
  Defined.

  Definition cup_level (q i : nat) :
    IsTrunc q (ZK i.+2 ->* ZK (q+i.+2)).
  Proof.
    refine (@istrunc_pmap _ i q (ZK i.+2) (ZK (q+i.+2)) (isconnected_em (G:=abgroup_Z) i.+1) _).
    rewrite cup_trunc_index; apply istrunc_em.
  Defined.

  Section Spherical.
    Context (i : nat).
    Local Notation d := (S (S i)).
    Context {A : Type@{Set}} (B : pType@{Set}) (p : A -> B)
      (spherical : forall b, merely (hfiber p b <~> Sphere@{Set} (S i)))
      (chart : hfiber p (point B) <~> Sphere@{Set} (S i))
      (connected_base : IsConnected (Tr 1) B).
    Local Definition orientation := orient_from_standard (S i) B (hfiber p)
      spherical chart connected_base (sphere_class (S i)).
    Definition thom_class_map : cone_pointed p ->* ZK d :=
      assemble_thom_representative p orientation.
    Definition euler_class_map : B -> ZK d := thom_class_map o pushr.
    Definition rank_cup := integral_cup (S i) d (cup_level d i).
    Definition integral_thom_map :
      Tr 0 (B -> ZK d) <~> Tr 0 (cone_pointed p ->* ZK (d+d)) :=
      spherical_thom_action (S i) rank_cup (sphere_class (S i))
        B p spherical chart connected_base
        (isequiv_integral_cup_on_sphere (S i) d (cup_level d i)).

    Definition integral_square :
      tr (n:=0) (cofiber_cup p rank_cup thom_class_map thom_class_map) =
        integral_thom_map (tr euler_class_map).
    Proof.
      exact (ap tr (path_pforall (cofiber_thom_square p rank_cup thom_class_map))).
    Defined.
  End Spherical.

  Local Definition connected_four : IsConnected (Tr 1) (psphere@{Set} 4) :=
    @isconnected_pred_add 0 1 _ (isconnected_sn 2).
  Local Definition connected_eight : IsConnected (Tr 1) (psphere@{Set} 8) :=
    @isconnected_pred_add 4 1 _ (isconnected_sn 6).

  Definition quaternionic_thom_class :=
    thom_class_map 2 (psphere@{Set} 4) quaternionic_projection
      (merely_spherical_hopf_fibers QuaternionAlgebra)
      (equiv_hopf_fiber_north QuaternionAlgebra) connected_four.
  Definition octonionic_thom_class :=
    thom_class_map 6 (psphere@{Set} 8) octonionic_projection
      (merely_spherical_hopf_fibers OctonionAlgebra)
      (equiv_hopf_fiber_north OctonionAlgebra) connected_eight.
  Definition quaternionic_thom_cup_square :=
    integral_square 2 (psphere@{Set} 4) quaternionic_projection
      (merely_spherical_hopf_fibers QuaternionAlgebra)
      (equiv_hopf_fiber_north QuaternionAlgebra) connected_four.
  Definition octonionic_thom_cup_square :=
    integral_square 6 (psphere@{Set} 8) octonionic_projection
      (merely_spherical_hopf_fibers OctonionAlgebra)
      (equiv_hopf_fiber_north OctonionAlgebra) connected_eight.
End Formulas.
