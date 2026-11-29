From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import Hemisphere FlagCells FlagDisk SignedFlags SignedAntipode VertexLinks StarTable StarCharts
 VertexAntipode OrbitDimension MarkedDimension FlagDimension OctahedralDimension.
Require DiagonalCharts ColoredCaps EdgeOrbits FlagOrbits.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module OctahedralVertexStars.
Module K:=VertexLinks.VertexLinks.
Module N:=StarTable.StarTable.
Module C:=ColoredCaps.ColoredCaps.
Module F:=FlagOrbits.FlagOrbits.
Module D:=OctahedralDimension.OctahedralDimension.
Module R:=F.R.
Module W:=D.W.
Module G:=DiagonalCharts.RotatingDiagonal.
Module A:=VertexAntipode.VertexAntipode.
Local Existing Instance G.bool_finite.
Local Existing Instance G.finite_axes.
Local Instance compatible_prop (x y:cap_label Bool):IsHProp (compatible x y).
Proof. destruct x,y;exact _. Defined.
Local Instance meets_prop (x y z:cap_label Bool):IsHProp (meets_cap x y z).
Proof. destruct x,y,z;exact _. Defined.
Local Instance certificate_prop `{Funext} (P:FlagPresentation)(v:flag_vertex P):IsHProp (K.star_at P v).
Proof. unfold K.star_at,K.star_data,K.edge_fit,K.face_fit. exact _. Qed.
Local Opaque StarCharts.StarCharts.all_stars N.graph_simple N.graph_loopless.
Section Charts.
Context `{Univalence}.
Local Definition chart (T:R.base):merely (full_presentation=F.presentation T).
Proof. pose proof (R.shape_locally T) as p. strip_truncations. apply tr.
 refine (SignedFlags.signed_coordinates_with_faces.1 @ _).
 refine (ap (fun I=>signed_axis_presentation I (fun _=>Bool)) (path_universe_uncurried SignedFlags.three_axes)^ @ _).
 exact (ap (fun l:R.signed_shape=>signed_axis_presentation l.1 l.2) p^). Defined.
Local Definition from_table (T:R.base)(Q:FlagPresentation->Type)(h:IsHProp(Q (F.presentation T)))
 (d:Q full_presentation):Q (F.presentation T).
Proof. pose proof (chart T) as p. strip_truncations. exact (transport Q p d). Defined.
Local Definition simple (T:R.base):K.simple (F.presentation T).
Proof. exact (from_table T K.simple _ N.graph_simple). Qed.
Local Definition loopless (T:R.base):K.loopless (F.presentation T).
Proof. exact (from_table T K.loopless _ N.graph_loopless). Qed.
Local Definition stars (T:R.base):forall v,K.star_at (F.presentation T) v.
Proof. exact (from_table T (fun P=>forall v,K.star_at P v) _ StarCharts.StarCharts.all_stars). Qed.

Local Instance signs_fin (T:R.base)(i:R.axes T):Finite (R.signs T i).
Proof. pose proof (W.sign_chart T i) as e. strip_truncations. exact (finite_equiv' Bool e^-1%equiv G.bool_finite). Defined.
Local Instance others_fin (T:R.base)(i:R.axes T):Finite (other_axis (R.axes T) i) :=
 finite_sigma (fun j=>j<>i).
Local Instance vert_fin (T:R.base):Finite (flag_vertex (F.presentation T)).
Proof. unfold F.presentation,signed_axis_presentation,SignedFlags.rv,SignedFlags.Vertex,SignedFlags.Edge,SignedFlags.Face. cbn. exact _. Qed.
Local Instance edge_fin (T:R.base):Finite (flag_edge (F.presentation T)).
Proof. unfold F.presentation,signed_axis_presentation,SignedFlags.re,SignedFlags.incidence01,SignedFlags.incidence12,
 SignedFlags.incidence02,SignedFlags.Vertex,SignedFlags.Edge,SignedFlags.Face. cbn. exact _. Qed.
Local Definition decision (T:R.base)(v w:flag_vertex (F.presentation T)):Decidable (K.incident (F.presentation T) v w).
Proof. apply (@decidable_finite_hprop _ (simple T v w)). unfold K.incident. apply finite_hfiber;exact _. Qed.
Local Definition label (T:R.base)(v:flag_vertex (F.presentation T)):=K.classify (F.presentation T) v _ (decision T v).
Local Definition code (T:R.base)(v:flag_vertex (F.presentation T)):K.coding (F.presentation T) v (label T v).
Proof. exact (K.classify_spec (F.presentation T) v _ (decision T v) (loopless T)). Qed.
Local Opaque label.
Local Definition link (T:R.base)(v:flag_vertex (F.presentation T)):=K.link (F.presentation T) v (label T v) (code T v) (stars T v).
Local Definition direction (T:R.base)(v:flag_vertex (F.presentation T)):
 link T v<~>D.direction T (C.flag_point (F.presentation T) v).
Proof.
 pose (h:=W.sign_chart T). pose (w:=A.opposite _ _ h v).
 refine (equiv_concat_r (ap tr (A.opposite_point _ _ h v)^) _ oE _).
 exact (K.direction (F.presentation T) _ v (label T v) (code T v) (stars T v) w
  (A.opposite_distinct _ _ h _ (G.axes_inhabited T) (G.others_exist T) v)
  (A.opposite_nonincident _ _ h v)).
Defined.

End Charts.
End OctahedralVertexStars.
