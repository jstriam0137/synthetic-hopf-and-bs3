From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require FlagOrbits PolygonTurns AxisPolygonOrientation.
Require Import SignedFlags FlagCells FiniteCellOrbits TorsorCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module EdgeOrbits.
Module F := FlagOrbits.FlagOrbits.
Module R := F.R.
Module C := PolygonTurns.PolygonTurns.
Module O := AxisPolygonOrientation.AxisPolygonOrientation.
Definition sides (T : R.base) := flag_edge (F.presentation T).

Section Choice.
Context `{Univalence}.
Local Definition in_face (T : R.base) (f : forall i, R.signs T i) (i : R.axes T) :
  other_axis (R.axes T) i :=
  snd (O.square_outgoing T i (f i) (inr (fun j => f j.1))).
Local Definition select_axes (T : R.base) (e : sides T) :
  {i : R.axes T & {j : R.axes T & (i<>j) * R.signs T i * R.signs T j}}%type.
Proof.
  destruct e as [[[m u] j]|[[f i]|[f i]]].
  - exists j.1,(C.complement T m j).1. split; [split|].
    + intro p. apply (C.complement_apart T m j), path_sigma_hprop. exact p^.
    + exact (u j).
    + exact (u (C.complement T m j)).
  - exists i,(in_face T f i).1. split; [split|].
    + exact (fun p => (in_face T f i).2 p^).
    + exact (f i).
    + exact (f (in_face T f i).1).
  - exists i,(in_face T f i).1. split; [split|].
    + exact (fun p => (in_face T f i).2 p^).
    + exact (f i).
    + exact (f (in_face T f i).1).
Defined.
Local Definition first (T : R.base) (e : sides T) : R.vertices T := (snd (fst (select_axes T e).2.2)).1.
Local Definition second (T : R.base) (e : sides T) : R.vertices T := (snd (select_axes T e).2.2).1.
Local Definition axis_of (i : R.axes R.origin) (s : R.signs R.origin i) :
  fst (R.vertices_at_origin s.1) = R.axes_at_origin i := ap R.axes_at_origin s.2.
Local Definition apart (e : sides R.origin) :
  fst (R.vertices_at_origin (first R.origin e)) <> fst (R.vertices_at_origin (second R.origin e)).
Proof.
  intro h. apply (fst (fst (select_axes R.origin e).2.2)), (equiv_inj R.axes_at_origin).
  exact ((axis_of _ _)^ @ h @ axis_of _ _).
Defined.
Local Instance axes_fin : Finite (R.axes R.origin) := F.origin_axes.
Local Instance signs_fin (i : R.axes R.origin) : Finite (R.signs R.origin i) := F.origin_sign i.
Local Instance others_fin (i : R.axes R.origin) : Finite (other_axis _ i) := F.others i.
Local Instance origin_finite : Finite (sides R.origin).
Proof. unfold sides, F.presentation, signed_axis_presentation, SignedFlags.re, SignedFlags.incidence01,
  SignedFlags.incidence12, SignedFlags.incidence02, SignedFlags.Edge, SignedFlags.Face. cbn. exact _. Defined.
Definition finite_edge_orbits : Finite (sig sides) :=
  free_orbit_finite R.origin (torsors_connected _) (finite_equiv' R.rotation F.turn_equiv F.rotations_finite)
    sides origin_finite (F.pair_stabilizer sides first second apart).
End Choice.
End EdgeOrbits.
