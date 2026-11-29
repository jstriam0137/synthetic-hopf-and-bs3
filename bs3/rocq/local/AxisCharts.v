From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Fin.
Require RotationTorsors OctahedralFrames.
Require Import SignedFlags FlagCells FanCollapse Hemisphere TorsorCoordinates.
Local Open Scope path_scope.

(** Marking an axis of an octahedron identifies the two caps
    independently of any numbering or choice of endpoints. *)
Section Axis.
Context `{Funext} {I : Type} `{IsHSet I, DecidablePaths I}
  (L : I -> Type) (i : I).
Local Notation P := (signed_axis_presentation I L).
Local Definition vertex_label (j : I) (s : L j) : cap_label (L i) :=
  match dec (j=i) with inl p => inl (transport L p s) | inr _ => inr tt end.
Local Definition edge_label (m : I) (u : forall j : other_axis I m, L j.1) : cap_label (L i) :=
  match dec (i=m) with inl _ => inr tt | inr d => inl (u (i;d)) end.
Definition axis_color (v : flag_vertex P) : cap_label (L i) :=
  match v with
  | inl z => vertex_label z.1 z.2
  | inr (inl z) => edge_label z.1 z.2
  | inr (inr f) => inl (f i)
  end.
Definition axis_edge (z : flag_edge P) :
  compatible (axis_color (flag_src P z)) (axis_color (flag_tgt P z)).
Proof.
  destruct z as [[[m u] [j d]]|[[f m]|[f j]]]; cbn [flag_src flag_tgt signed_axis_presentation
    SignedFlags.src SignedFlags.tgt SignedFlags.edge_in_face axis_color].
  - change (compatible (vertex_label j (u (j;d))) (edge_label m u)).
    unfold vertex_label, edge_label. destruct (dec (j=i)) as [p|p].
    + destruct p. destruct (dec (j=m)) as [h|h].
      * exact tt.
      * exact (@ap _ (L j) (fun n : j<>m => u (j;n)) _ _ (path_ishprop d h)).
    + destruct (dec (i=m)); exact tt.
  - change (compatible (edge_label m (fun u => f u.1)) (inl (f i))).
    unfold edge_label. destruct (dec (i=m)); [exact tt | reflexivity].
  - change (compatible (vertex_label j (f j)) (inl (f i))).
    unfold vertex_label. destruct (dec (j=i)) as [p|p]; [exact (apD f p)|exact tt].
Defined.
Definition axis_triangle (t : flag_triangle P) :
  meets_cap (axis_color (flag_src P (flag_first P t)))
    (axis_color (flag_tgt P (flag_first P t))) (axis_color (flag_tgt P (flag_last P t))).
Proof.
  destruct t as [[f m] [j d]]. cbn.
  unfold vertex_label, edge_label. destruct (dec (j=i)), (dec (i=m)); exact tt.
Defined.
Definition axis_equator := equator_graph axis_color.
Definition axis_projection `{IsHSet (L i)} :
  signed_axis_sphere I L -> Join (L i) axis_equator :=
  projection axis_color axis_edge axis_triangle.
End Axis.

Module RotatingChart.
Module R := RotationTorsors.RotationTorsors.
Module W := OctahedralFrames.OctahedralFrames.
Local Instance axes_decidable `{Univalence} (T : R.base) : DecidablePaths (R.axes T).
Proof.
  pose (set_axes := OctahedralOrbits.OctahedralOrbits.axes_set T).
  pose proof (R.shape_locally T) as e. simple refine (Trunc_rec _ e). intro p.
  change (DecidablePaths (R.shape T).1). rewrite p. exact _.
Defined.
Local Instance are_axes `{Funext} (T : R.base) : IsHSet (R.axes T) := _.
Local Instance are_signs `{Funext} (T : R.base) (i : R.axes T) : IsHSet (R.signs T i) := _.
Definition equator `{Univalence} (T : R.base) (i : R.axes T) := axis_equator (R.signs T) i.
Definition polar_map `{Univalence} (T : R.base) (i : R.axes T) :
  W.sphere T -> Join (R.signs T i) (equator T i) := axis_projection (R.signs T) i.
End RotatingChart.
