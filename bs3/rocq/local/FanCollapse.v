From HoTT Require Import Basics Types Colimits.GraphQuotient.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags.

Local Open Scope path_scope.
(** The cellular map to a suspension collapses a cap onto its pole and
    retains the equatorial incidences. Triangle proofs are shared by all
    colorings of the octahedron. *)
Section Fan.
Context {S U : Type} (arc : U -> U -> Type).
Definition graph := GraphQuotient arc.
Definition image (i : S + U) : Join S graph :=
  match i with inl s => joinl s | inr u => joinr (gq u) end.
Inductive side : S + U -> S + U -> Type :=
| at_pole (s : S) : side (inl s) (inl s)
| outgoing (s : S) (u : U) : side (inl s) (inr u)
| incoming (u : U) (s : S) : side (inr u) (inl s)
| equatorial (u v : U) (e : arc u v) : side (inr u) (inr v).
Definition edge_path {a b} (p : side a b) : image a = image b :=
  match p in side i j return image i = image j with
  | at_pole _ => 1
  | outgoing s u => jglue s (gq u)
  | incoming u s => (jglue s (gq u))^
  | equatorial _ _ e => ap joinr (gqglue e)
  end.

Inductive chamber : forall {i j k}, side i j -> side j k -> side i k -> Type :=
| cap_point s : chamber (at_pole s) (at_pole s) (at_pole s)
| cap_first s u : chamber (at_pole s) (outgoing s u) (outgoing s u)
| cap_middle s u : chamber (outgoing s u) (incoming u s) (at_pole s)
| cap_last s u : chamber (incoming u s) (at_pole s) (incoming u s)
| fan_first s u v (e : arc u v) : chamber (outgoing s u) (equatorial u v e) (outgoing s v)
| fan_middle s u v (e : arc u v) : chamber (incoming u s) (outgoing s v) (equatorial u v e)
| fan_last s u v (e : arc u v) : chamber (equatorial u v e) (incoming v s) (incoming u s).
Local Definition radial_naturality (s : S) {x y : graph} (p : x=y) :
  jglue s x @ ap joinr p = jglue s y.
Proof. destruct p. apply concat_p1. Defined.
Local Definition radial_return (s : S) {x y : graph} (p : x=y) :
  ap joinr p @ (jglue s y)^ = (jglue s x)^.
Proof. destruct p. apply concat_1p. Defined.
Definition chamber_path {a b c} {p : side a b} {q : side b c} {r : side a c}
  (t : chamber p q r) : edge_path p @ edge_path q = edge_path r.
Proof.
  destruct t; cbn [edge_path].
  - reflexivity.
  - apply concat_1p.
  - apply concat_pV.
  - apply concat_p1.
  - apply radial_naturality.
  - apply moveR_Vp. symmetry. apply radial_naturality.
  - apply radial_return.
Defined.

(** On the signed flag presentation the incidence endpoint witnesses
    compute to reflexivity. A coloring and these seven triangle shapes
    provide a map into the join, uniformly in the moving sign labels. *)
Section FromFlags.
Context {I : Type} {L : I -> Type}.
Local Notation P := (signed_axis_presentation I L).
Context (color : flag_vertex P -> S + U)
  (edge : forall e : flag_edge P, side (color (flag_src P e)) (color (flag_tgt P e)))
  (tri : forall t : flag_triangle P,
   chamber (edge (flag_first P t)) (edge (flag_last P t)) (edge (flag_long P t))).
Definition map_to_fan `{Funext} : signed_axis_sphere I L -> Join S graph.
Proof.
  apply (flag_cells_equiv P _)^-1. exists (image o color).
  exists (fun e => edge_path (edge e)). intro t.
  unfold triangle_word. cbn [signed_axis_presentation flag_12 flag_23 flag_01].
  rewrite !concat_p1, (chamber_path (tri t)). apply concat_pV.
Defined.
End FromFlags.
End Fan.
