Require BinaryOctahedral.
From HoTT Require Import Basics Types Truncations.
From HoTT.Spaces Require Import Finite.
Require Import TorsorCoordinates TorsorInduction SignedFlags EquatorPolygon PolygonWalkWeight.
Require AxisPolygonPeriod DiagonalPolygonPeriod.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolygonTourSigns.
Module OA := OctahedralAction.OctahedralAction.
Module W := PolygonTurns.PolygonTurns.
Module R := RotationTorsors.RotationTorsors.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Definition reverse_frame (u v w:OA.vertex) :
  R.positive_frame (OA.antipode u) v w =
    if AxisPolygonPeriod.AxisPolygonPeriod.A.distinct (fst u) (fst v) (fst w) then negb (R.positive_frame u v w) else false.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex u. OA.each_vertex v. OA.each_vertex w. reflexivity. Qed.
Section Square.
Context `{Univalence} (T:R.base) (i:R.axes T) (p:R.signs T i).
Local Notation C := (square_corners (R.signs T) i).
Local Notation E := (square_sides (R.signs T) i).
Local Notation F := (square_flags (R.signs T) i).
Local Notation corner := (AxisPolygonPeriod.AxisPolygonPeriod.A.corner_of T i).
Local Notation out := (AxisPolygonPeriod.AxisPolygonPeriod.A.square_outgoing T i p).
Local Notation step := (after_side corner fst out).
Local Notation opposite := (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i p).
Definition square_opposite_bit (z:F) : AxisPolygonPeriod.AxisPolygonPeriod.A.flag_bit T i opposite z = negb (AxisPolygonPeriod.AxisPolygonPeriod.A.flag_bit T i p z).
Proof.
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro q.
  unfold AxisPolygonPeriod.AxisPolygonPeriod.A.flag_bit. rewrite <- (W.orientation_at T _ _ _ q), <- (W.orientation_at T p.1 _ _ q).
  unfold W.frame_value. change (R.positive_frame (OA.antipode (p.1.1 q))
    ((fst z (snd z)).1.1 q) ((fst z (W.complement T i (snd z))).1.1 q) =
    negb (R.positive_frame (p.1.1 q) ((fst z (snd z)).1.1 q) ((fst z (W.complement T i (snd z))).1.1 q))).
  rewrite reverse_frame, (AxisPolygonPeriod.AxisPolygonPeriod.A.frame_distinct T i p q (snd z) (fst z (snd z)) (fst z (W.complement T i (snd z)))).
  reflexivity.
Defined.
Definition square_pole_apart : opposite<>p.
Proof. intro h. simple refine (Trunc_rec _ (torsor_inhabited T)). intro q.
  exact (not_fixed_negb _ (ap (fun s:R.signs T i=>snd (s.1.1 q)) h)).
Defined.
Local Definition two_steps (x:C) : step (step x)<>x.
Proof.
  intro h. pose proof ((AxisPolygonPeriod.AxisPolygonPeriod.corner_half_turn T i p x)^ @ h) as r.
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro q.
  exact (not_fixed_negb _ (ap (fun v:C=>snd (v.2.1.1 q)) r)).
Defined.
Definition square_no_return (x:C) : corners_avoid step x 2 (step x).
Proof. split; [intro e; exact (two_steps x (ap step e @ e))|exact (two_steps x,tt)]. Defined.
End Square.

Local Definition face_opposite_act r z : W.opposite (W.D.act r z)=W.D.act r (W.opposite z).
Proof. destruct z as [j b]. apply path_prod; [reflexivity|].
  change (negb (BinaryOctahedral.BinaryOctahedral.eqb b (W.M.image_sign r j OA.x_axis))=BinaryOctahedral.BinaryOctahedral.eqb (negb b) (W.M.image_sign r j OA.x_axis)).
  destruct b, (W.M.image_sign r j OA.x_axis); reflexivity.
Defined.
Local Definition inverse_axis (p:W.D.oriented) (j:OA.axis) :
  W.hex_axis (W.opposite p) j = W.hex_axis p (W.hex_axis p j).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. destruct p as [p [|]]; OA.enumerate_by W.M.all_diag_sound p; OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3) j; reflexivity. Qed.
Section Hexagon.
Context `{Univalence} (T:R.base) (d:W.M.diagonals T) (s:W.D.poles T d).
Local Existing Instance W.D.finite_axes.
Local Existing Instance W.D.finite_poles.
Local Notation I := (R.axes T).
Local Notation V := (hex_corners (W.D.others_exist T) (R.signs T) (W.D.side_at T d)).
Local Notation F := (hex_flags (W.D.axes_inhabited T) (W.D.others_exist T) (R.signs T) (W.D.side_at T d)).
Local Notation corner := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.corner_of T d).
Local Notation edge := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.side_of_flag T d).
Local Notation out := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.hex_outgoing T d s).
Local Notation step := (after_side corner edge out).
Definition hex_opposite : W.D.poles T d.
Proof.
  exists (map_coordinates R.rotation_group W.opposite face_opposite_act T s.1).
  refine (_ @ s.2). apply path_sigma_hprop, path_forall; reflexivity.
Defined.
Definition hex_pole_apart : hex_opposite<>s.
Proof.
  intro h. simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  exact (not_fixed_negb _ (ap (fun p:W.D.poles T d => snd (p.1.1 t)) h)).
Defined.
Local Definition inverse_axis_at (m:I) : W.axis_cycle T hex_opposite.1 m =
  (W.complement T m (W.cycle_other T s.1 m)).1.
Proof.
  refine (_ @ (W.cycle_third T s.1 m)^). apply path_sigma_hprop, path_forall. intro t.
  apply inverse_axis.
Defined.
Local Definition complementary_colors (a b c:W.D.poles T d) (h:b<>c) :
  @BinaryOctahedral.BinaryOctahedral.eqb _ (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.dec_side T d) a c = negb (@BinaryOctahedral.BinaryOctahedral.eqb _ (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.dec_side T d) a b).
Proof.
  unfold BinaryOctahedral.BinaryOctahedral.eqb. destruct (@dec _ (@dec_paths _ (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.dec_side T d) a c)) as [u|u],
    (@dec _ (@dec_paths _ (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.dec_side T d) a b)) as [v|v]; try reflexivity.
  - contradiction (h (v^ @ u)).
  - contradiction (h (DiagonalPolygonPeriod.DiagonalPolygonPeriod.opposite_spec T d s a b v @ (DiagonalPolygonPeriod.DiagonalPolygonPeriod.opposite_spec T d s a c u)^)).
Defined.
Definition hex_opposite_bit (z:F) : DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.flag_bit T d hex_opposite z=negb (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.flag_bit T d s z).
Proof.
  unfold DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.flag_bit. rewrite inverse_axis_at. apply complementary_colors.
  exact (DiagonalPolygonPeriod.DiagonalPolygonPeriod.opposite_edge_values T d s (corner z)).
Defined.
Local Notation key := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_key T d s).
Local Notation go := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.progress T d s).
Local Notation cycle := (W.axis_cycle T s.1).
Local Definition key_step (x:V) : key (step x)=go (key x) := DiagonalPolygonPeriod.DiagonalPolygonPeriod.advance_corner T d s x.
Definition hex_no_return (x:V) : corners_avoid step x 3 (step x).
Proof.
  split.
  - intro q. apply (W.cycle_free T s.1 (fst (key x))).
    exact (ap fst ((key_step x)^ @ ap key q)).
  - split.
    + intro q. apply (DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.twice_free T d s (fst (key x))).
      exact (ap fst ((key_step (step x) @ ap go (key_step x))^ @ ap key q)).
    + split; [|exact tt]. intro q.
      pose (walk := key_step (step (step x)) @ ap go (key_step (step x)) @
        ap (go o go) (key_step x) @ DiagonalPolygonPeriod.DiagonalPolygonPeriod.triple_progress T d s (key x)).
      pose (h := walk^ @ ap key q).
      pose (b := DiagonalPolygonPeriod.DiagonalPolygonPeriod.Hx.center_bit T d s s).
      apply (not_fixed_negb (b (snd (key x)))).
      refine ((eisretr b _)^ @ ap b (ap snd h)).
Defined.
End Hexagon.
End PolygonTourSigns.
