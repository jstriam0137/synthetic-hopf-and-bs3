From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require BinaryOctahedral OctahedralAction RotationTorsors OctahedralOrbits.
Require Import SignedFlags TorsorCoordinates FiniteCellOrbits FlagCells.
Local Open Scope path_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagOrbits.
Module OA := OctahedralAction.OctahedralAction.
Module R := RotationTorsors.RotationTorsors.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Definition fixing_test (r : R.rotation) (v w : OA.vertex) :=
  orb (BinaryOctahedral.BinaryOctahedral.eqb (fst v) (fst w)) (orb (negb (BinaryOctahedral.BinaryOctahedral.eqb (R.act r v) v))
    (orb (negb (BinaryOctahedral.BinaryOctahedral.eqb (R.act r w) w)) (BinaryOctahedral.BinaryOctahedral.eqb r R.identity))).
Local Definition fixing_test_true (r : R.rotation) (v w : OA.vertex) : fixing_test r v w = true.
Proof. OA.each_vertex w. OA.each_vertex v. OA.enumerate_by R.all_rot_sound r. reflexivity. Qed.
Definition two_corners_determine_rotation (r : R.rotation) (v w : OA.vertex)
  (diff : fst v <> fst w) (fixv : R.act r v = v) (fixw : R.act r w = w) : r=R.identity.
Proof.
  pose proof (fixing_test_true r v w) as h. unfold fixing_test, BinaryOctahedral.BinaryOctahedral.eqb in h.
  destruct (dec (fst v=fst w)) as [e|]; [contradiction (diff e)|].
  destruct (dec (R.act r v=v)) as [ev|nv]; [|contradiction (nv fixv)].
  destruct (dec (R.act r w=w)) as [ew|nw]; [|contradiction (nw fixw)].
  destruct (dec (r=R.identity)) as [e|]; [exact e|discriminate h].
Defined.

Local Definition turn_equiv `{Univalence} : R.rotation <~> (R.origin=R.origin) :=
  (torsor_path_isom R.rotation_group R.origin R.origin)^-1 oE (regular_automorphisms R.rotation_group)^-1
    oE Build_Equiv _ _ (@inv R.rotation_group _) _.
Local Definition identity_turn `{Univalence} : turn_equiv R.identity = 1.
Proof.
  apply (equiv_inj (torsor_loops R.rotation_group)).
  change (regular_automorphisms R.rotation_group
   (torsor_path_isom R.rotation_group R.origin R.origin ((torsor_path_isom R.rotation_group R.origin R.origin)^-1 ((regular_automorphisms R.rotation_group)^-1 (R.inverse R.identity)))) = R.identity).
  rewrite eisretr, eisretr. reflexivity.
Defined.
Local Definition selection_transport {B : Type} {D E : B -> Type} (u : forall t, D t -> E t)
  {s t : B} (p : s=t) (v : D s) : transport E p (u s v) = u t (transport D p v).
Proof. destruct p. reflexivity. Defined.

Definition pair_stabilizer `{Univalence} (D : R.base -> Type)
  (first second : forall T, D T -> R.vertices T)
  (different : forall x : D R.origin,
     fst (R.vertices_at_origin (first R.origin x)) <> fst (R.vertices_at_origin (second R.origin x)))
  (x : D R.origin) (p : R.origin=R.origin) (fixed : transport D p x = x) : p=1.
Proof.
  revert p fixed. equiv_intro turn_equiv r. intro fixed.
  apply (fun eq => ap turn_equiv eq @ identity_turn).
  refine (two_corners_determine_rotation r _ _ (different x) _ _).
  all: refine ((R.vertex_monodromy r _)^ @ ap R.vertices_at_origin _).
  - exact (selection_transport first (turn_equiv r) x @ ap (first R.origin) fixed).
  - exact (selection_transport second (turn_equiv r) x @ ap (second R.origin) fixed).
Defined.

Definition presentation (T : R.base) := signed_axis_presentation (R.axes T) (R.signs T).
Definition chambers (T : R.base) := flag_triangle (presentation T).
Local Definition first_corner (T : R.base) (u : chambers T) : R.vertices T := (fst u.1 u.2.1).1.
Local Definition second_corner (T : R.base) (u : chambers T) : R.vertices T := (fst u.1 (snd u.1)).1.
Section AtOrigin.
Context `{Univalence}.
Local Definition vertex_axis (i : R.axes R.origin) (s : R.signs R.origin i) :
  fst (R.vertices_at_origin s.1) = R.axes_at_origin i := ap R.axes_at_origin s.2.
Local Definition chamber_distinct (c : chambers R.origin) :
  fst (R.vertices_at_origin (first_corner R.origin c)) <>
  fst (R.vertices_at_origin (second_corner R.origin c)).
Proof.
  intro p. apply c.2.2. apply (equiv_inj R.axes_at_origin).
  exact ((vertex_axis _ _)^ @ p @ vertex_axis _ _).
Defined.
Local Instance rotations_finite : Finite R.rotation := finite_prod _ _.
Local Instance origin_axes : Finite (R.axes R.origin) := finite_equiv' (Fin 3) R.axes_at_origin^-1%equiv _.
Local Instance origin_sign (i : R.axes R.origin) : Finite (R.signs R.origin i).
Proof.
  apply (finite_equiv' Bool (R.signs_at_origin i)^-1%equiv).
  refine (Build_Finite Bool 2 (tr _)). snapply equiv_adjointify.
  - intros [|]; [exact (inr tt)|exact (inl (inr tt))].
  - intros [[[]|[]]|[]]; [exact false|exact true].
  - intros [[[]|[]]|[]]; reflexivity.
  - intros []; reflexivity.
Defined.
Local Instance others (i : R.axes R.origin) : Finite (other_axis _ i) := finite_sigma (fun j => j<>i).
Local Instance chamber_origin : Finite (chambers R.origin).
Proof. unfold chambers, presentation, signed_axis_presentation, SignedFlags.flags, SignedFlags.Face. cbn. exact _. Defined.
Definition finite_chamber_orbits : Finite (sig chambers) :=
  free_orbit_finite R.origin (torsors_connected _) (finite_equiv' R.rotation turn_equiv rotations_finite)
    chambers chamber_origin (pair_stabilizer chambers first_corner second_corner chamber_distinct).
End AtOrigin.
End FlagOrbits.
