Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations HFiber Colimits.Coeq.
Require Import SignedFlags EquatorPolygon.
Require PolygonSemicircles PolygonTurns AxisPolygonOrientation.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module AxisPolygonPeriod.
Module A := AxisPolygonOrientation.AxisPolygonOrientation.
Module W := PolygonTurns.PolygonTurns.
Module R := W.R.
Module OA := W.OA.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

Local Definition positive_next u v w : (if R.positive_frame u v w then BinaryOctahedral.BinaryOctahedral.eqb (W.square_next u v) w else true) = true.
Proof. OA.each_vertex w. OA.each_vertex v. OA.each_vertex u. reflexivity. Qed.
Local Definition signed_antipode (T : R.base) (v : R.vertices T) : R.vertices T :=
  TorsorCoordinates.map_coordinates R.rotation_group OA.antipode (fun r z => (OA.rotate_antipode (R.lift r) z)^) T v.
Local Definition negate_sign `{Funext} (T:R.base) (j:R.axes T) (a:R.signs T j) : R.signs T j.
Proof.
  exists (signed_antipode T a.1). refine (_ @ a.2). apply path_sigma_hprop, path_forall; reflexivity.
Defined.
Local Definition negate_frame (u v w:OA.vertex) : R.positive_frame u (OA.antipode v) (OA.antipode w)=R.positive_frame u v w.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex w. OA.each_vertex v. OA.each_vertex u. reflexivity. Qed.

Section Marked.
Context `{Univalence} (T:R.base) (i:R.axes T) (p:R.signs T i).
Local Notation C := (square_corners (R.signs T) i).
Local Notation E := (square_sides (R.signs T) i).
Local Notation D := (square_flags (R.signs T) i).
Local Notation out := (A.square_outgoing T i p).
Local Notation corner := (A.corner_of T i).
Local Notation bit := (A.flag_bit T i p).
Local Definition chosen (x:C) := out (inl x).
Local Definition forward (x:C) : E := fst (chosen x).
Local Definition finish (u:E) : C := corner (out (inr u)).
Local Definition advance (x:C) := finish (forward x).
Local Definition vertex (v:C) : R.vertices T := v.2.1.
Local Definition vertex_injective {v w:C} (h:vertex v=vertex w) : v=w.
Proof.
  destruct v as [[j a] [u z]], w as [[k b] [v y]]. cbn in h, z, y. destruct h.
  cbn in a,b. destruct z,y. rewrite (path_ishprop a b). reflexivity.
Defined.
Definition flip_corner (v:C) : C := (v.1;negate_sign T v.1.1 v.2).
Definition flip_side (u:E) : E := fun j => negate_sign T j.1 (u j).
Local Definition flip_flag (z:D) : D := (flip_side (fst z),snd z).
Local Definition flip_bit (z:D) : bit (flip_flag z)=bit z.
Proof.
  simple refine (Trunc_rec _ (TorsorInduction.torsor_inhabited T)). intro q.
  unfold A.flag_bit. rewrite <- (W.orientation_at T _ _ _ q), <- (W.orientation_at T p.1 ((fst z (snd z)).1)
    ((fst z (W.complement T i (snd z))).1) q). apply negate_frame.
Defined.
Local Definition lift_corner (z:D) (h:bit z=true) : chosen (corner z)=z :=
  ap pr1 (@contr _ (A.positive T i p (corner z)) (z;(1,h))).
Local Definition lift_side (z:D) (h:bit z=false) : out (inr (fst z))=z :=
  ap pr1 (@contr _ (A.negative T i p (fst z)) (z;(1,h))).
Local Definition chosen_corner (x:C) : corner (chosen x)=x := fst (@center _ (A.positive T i p x)).2.
Local Definition chosen_positive (x:C) : bit (chosen x)=true := snd (@center _ (A.positive T i p x)).2.
Local Definition between (u:E) (j:other_axis (R.axes T) i) (h:bit (u,j)=true) :
  vertex (finish u)=W.square_vertex_turn T p.1 (u j).1.
Proof.
  pose (k := W.complement T i j).
  assert (b : bit (u,k)=false) by exact (A.bit_swap T i p u j @ ap negb h).
  unfold finish. rewrite (lift_side (u,k) b). apply path_sigma_hprop, path_forall. intro t.
  symmetry. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. pose proof (W.orientation_at T p.1 (u j).1 (u k).1 t @ h) as q.
  pose proof (positive_next (p.1.1 t) ((u j).1.1 t) ((u k).1.1 t)) as ok.
  unfold W.frame_value in q. rewrite q in ok. exact ok.
Defined.
Local Definition advances (x:C) : vertex (advance x)=W.square_vertex_turn T p.1 (vertex x).
Proof.
  refine (between (fst (chosen x)) (snd (chosen x)) _ @ ap (W.square_vertex_turn T p.1 o vertex) (chosen_corner x)).
  exact (chosen_positive x).
Defined.
Definition corner_half_turn (x:C) : advance (advance x)=flip_corner x.
Proof.
  apply vertex_injective. refine (advances (advance x) @ ap (W.square_vertex_turn T p.1) (advances x) @ _).
  apply path_sigma_hprop, path_forall. intro t. apply W.square_twice.
  rewrite (A.coord_axis T t p), (A.coord_axis T t x.2). exact (W.axis0 T i x.1 t).
Defined.
Local Definition forward_flip (x:C) : forward (flip_corner x) = flip_side (forward x).
Proof.
  refine (ap forward (ap flip_corner (chosen_corner x))^ @ _).
  exact (ap fst (lift_corner (flip_flag (chosen x)) (flip_bit (chosen x) @ chosen_positive x))).
Defined.
Local Definition side_origin (u:E) : {x:C & forward x=u}.
Proof.
  pose (e := A.edge_bit T i p). pose (z := e^-1 (u,true)).
  exists (corner z). refine (ap fst (lift_corner z (ap snd (eisretr e (u,true)))) @ ap fst (eisretr e (u,true))).
Defined.
Definition side_half_turn (u:E) : forward (finish (forward (finish u))) = flip_side u.
Proof.
  destruct (side_origin u) as [v q]. destruct q.
  exact (ap forward (corner_half_turn v) @ forward_flip v).
Defined.
Definition node (x:C + E) : C + E := match x with inl v => inr (forward v) | inr u => inl (finish u) end.
Definition node_is_incidence (x:C + E) : node x = PolygonSemicircles.polygon_next corner fst out x.
Proof. destruct x; reflexivity. Defined.
Local Opaque forward finish.
Definition square_node_half (x:C + E) : node (node (node (node x))) = functor_sum flip_corner flip_side x.
Proof.
  destruct x as [v|u].
  - change (@inl C E (advance (advance v))=inl (flip_corner v)).
    exact (@ap C (C + E) (@inl C E) _ _ (corner_half_turn v)).
  - change (@inr C E (forward (finish (forward (finish u))))=inr (flip_side u)).
    exact (@ap E (C + E) (@inr C E) _ _ (side_half_turn u)).
Defined.
End Marked.
End AxisPolygonPeriod.
