From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout Coeq.
From HoTT.Homotopy Require Import Suspension.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Spaces.Finite Require Import Finite.
Require FlagOrbits EdgeOrbits OctahedralFrames.
Require Import FlagCells FlagDimension OrbitDimension MarkedDimension SpinAxis SignedFlags.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** The tangent circle at any point of any octahedral sphere has
    homotopy dimension one. We use the mere charts only to prove a
    proposition, without choosing a global framing. *)
Definition sphere_path_circle `{Univalence} (x y : Sphere 2) :
  merely (Circle <~> (@tr 2 (Sphere 2) x = tr y)).
Proof.
  pose proof (merely_path_is0connected (Sphere 2) North x) as p.
  pose proof (merely_path_is0connected (Sphere 2) South y) as q.
  strip_truncations. destruct p,q. apply tr.
  exact (axis_equator_at_pole (Sphere 1) (tr idpath) oE equiv_S1_Circle^-1).
Defined.

Definition dimension_finite_sum `{Univalence} {I : Type} (n : nat) (h : Finite I)
  (Q : I -> Type) (d : forall i, dimension_at_most n (Q i)) : dimension_at_most n (sig Q).
Proof.
  intros P c. pose (V := fun i => forall v, P (i;v)).
  assert (k : forall i, IsConnected (Tr (-1)) (V i)).
  { intro i. refine (contr_inhabited_hprop (merely (V i)) _).
    exact (d i _ (fun w => c (i;w))). }
  apply (Trunc_functor (-1) (fun (s : forall i, V i) z => s z.1 z.2)).
  exact (@center (merely (forall i, V i)) (@finite_sections_connected _ I h (-1) V k)).
Defined.

Module OctahedralDimension.
Module W := OctahedralFrames.OctahedralFrames.
Module R := W.R.
Module F := FlagOrbits.FlagOrbits.
Definition direction `{Univalence} (T : R.base) := axis_direction (W.reflection T).
Definition direction_circle `{Univalence} (T : R.base) (x : W.sphere T) :
  merely (Circle <~> direction T x).
Proof.
  unfold direction, axis_direction.
  generalize (W.reflection T x). generalize x. pose proof (W.sphere_chart T) as e. strip_truncations.
  rewrite e. intros x' y'. exact (sphere_path_circle x' y').
Defined.
Definition tangent_over_finite_orbits `{Univalence} (D : R.base -> Type)
  (h : Finite (sig D)) (x : forall T, D T -> W.sphere T) :
  dimension_at_most 1 {T : R.base & {v : D T & direction T (x T v)}}.
Proof.
  pose (Q := fun z : sig D => direction z.1 (x z.1 z.2)).
  refine (dimension_equiv 1 (equiv_sigma_assoc D Q)^-1%equiv _).
  apply (dimension_finite_sum 1 h Q). intro z.
  pose proof (direction_circle z.1 (x z.1 z.2)) as e. strip_truncations.
  exact (dimension_equiv 1 e dimension_circle).
Defined.
Definition face_orbit_dimension `{Univalence} : dimension_at_most 1 (face_frames F.presentation direction) :=
  tangent_over_finite_orbits F.chambers F.finite_chamber_orbits (fun T a => pushr a).
Definition edge_orbit_dimension `{Univalence} : dimension_at_most 1 (edge_frames F.presentation direction) :=
  tangent_over_finite_orbits EdgeOrbits.EdgeOrbits.sides EdgeOrbits.EdgeOrbits.finite_edge_orbits
     (fun T e => pushl (coeq (flag_tgt (F.presentation T) e))).
Definition dimension_from_vertices `{Univalence}
  (corners : dimension_at_most 3 (corner_frames F.presentation direction)) : dimension_at_most 3 W.octahedral_frames :=
  dimension_flag_frames F.presentation direction corners (dimension_succ 1 _ edge_orbit_dimension) face_orbit_dimension.
End OctahedralDimension.
