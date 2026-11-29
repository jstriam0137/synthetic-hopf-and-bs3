Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Circle Finite.
Require Import TorsorInduction SignedFlags EquatorPolygon PolygonSemicircles PolygonWalkWeight CertifiedPolygonTours.
Require SquareSemicircles SquareTour FlagNormalChart PolygonTourSigns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagSquareWalk.
Module W := PolygonTurns.PolygonTurns.
Module OA := OctahedralAction.OctahedralAction.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Opaque outgoing_from_marks AxisPolygonOrientation.AxisPolygonOrientation.positive AxisPolygonOrientation.AxisPolygonOrientation.negative.
Local Definition start_bit (d:W.M.diagonal) (p:OA.vertex) :
  let i:=fst p in let j:=FlagNormalChart.FlagNormalChart.plus_axis d p in
  W.R.positive_frame p (FlagNormalChart.FlagNormalChart.N.component d i j) (FlagNormalChart.FlagNormalChart.N.component d i (W.third i j)) = true.
Proof.
  cbv zeta. OA.each_vertex p. OA.enumerate_by W.M.all_diag_sound d. reflexivity.
Qed.
Local Definition complementary {X K:Type} (pair:X <~> (K*Bool)) (a b:X)
  (neq:a<>b) (same:fst (pair a)=fst (pair b)) : snd (pair b)=negb (snd (pair a)).
Proof.
  apply negb_ne. intro p. apply neq, (equiv_inj pair). exact (path_prod' same p^).
Defined.
Section Flag.
Context `{Univalence} (T:W.R.base) (i:W.R.axes T) (d:W.M.diagonals T) (s:W.R.signs T i).
Local Notation P := (W.R.signs T i).
Local Notation C := (square_corners (W.R.signs T) i).
Local Notation E := (square_sides (W.R.signs T) i).
Local Notation J := (other_axis (W.R.axes T) i).
Local Notation corner := (AxisPolygonOrientation.AxisPolygonOrientation.corner_of T i).
Local Notation bit p := (AxisPolygonOrientation.AxisPolygonOrientation.flag_bit T i p).
Local Notation lab := (FlagNormalChart.FlagNormalChart.edges T i d).
Local Notation q := (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i s).
Local Notation normal := (FlagNormalChart.FlagNormalChart.normal_side T i d true).
Definition first_flag (p:P) := lab ((true,p),true).
Definition second_flag (p:P) := lab ((true,p),false).
Definition third_flag (p:P) := lab ((false,p),false).
Definition fourth_flag (p:P) := lab ((false,p),true).
Local Definition corner_read (b:Bool) (p:P) (z:Bool) : corner (lab ((b,p),z))=FlagNormalChart.FlagNormalChart.corners T i d (b,p).
Proof.
  pose (h := FlagNormalChart.FlagNormalChart.source_square T i d ((b,p),z)).
  exact (ap (fun x:C + E => match x with inl c=>c | inr _=>FlagNormalChart.FlagNormalChart.corners T i d (b,p) end) h^).
Defined.
Local Definition first_on_normal (p:P) : bit p (first_flag p)=true.
Proof.
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  pose (j := (FlagNormalChart.FlagNormalChart.normal_other_labels T i d)^-1 p).
  change (W.orientation T p.1 (normal j).1 (normal (W.complement T i j)).1=true).
  rewrite !(FlagNormalChart.FlagNormalChart.positive_normal_component T i d).
  refine ((W.orientation_at T p.1 _ _ t)^ @ _).
  change (W.R.positive_frame (p.1.1 t)
      (FlagNormalChart.FlagNormalChart.N.component (d.1 t) (i.1 t) (FlagNormalChart.FlagNormalChart.plus_axis (d.1 t) (p.1.1 t)))
      (FlagNormalChart.FlagNormalChart.N.component (d.1 t) (i.1 t) (W.third (i.1 t) (FlagNormalChart.FlagNormalChart.plus_axis (d.1 t) (p.1.1 t))))=true).
  rewrite <- (AxisPolygonOrientation.AxisPolygonOrientation.coord_axis T t p). apply start_bit.
Defined.
Definition first_negative : bit s (first_flag q)=false.
Proof.
  pose proof ((PolygonTourSigns.PolygonTourSigns.square_opposite_bit T i s (first_flag q))^ @ first_on_normal q) as h.
  change (negb (bit s (first_flag q))=true) in h.
  destruct (bit s (first_flag q)); [discriminate h|reflexivity].
Defined.
Definition second_positive : bit s (second_flag q)=true.
Proof.
  refine (complementary (AxisPolygonOrientation.AxisPolygonOrientation.corner_bit T i s) (first_flag q) (second_flag q) _ _ @ ap negb first_negative).
  - intro p. exact (true_ne_false (ap snd (equiv_inj lab p))).
  - exact (corner_read true q true @ (corner_read true q false)^).
Defined.
Local Opaque FlagNormalChart.FlagNormalChart.sides FlagNormalChart.FlagNormalChart.corners.
Definition third_negative : bit s (third_flag q)=false.
Proof.
  assert (e:fst (second_flag q)=fst (third_flag q)).
  { change (FlagNormalChart.FlagNormalChart.sides T i d (inr q)=FlagNormalChart.FlagNormalChart.sides T i d (inr q)).
    reflexivity. }
  assert (n:second_flag q<>third_flag q).
  { intro p. exact (true_ne_false (ap (fst o fst) (equiv_inj lab p))). }
  exact (complementary (AxisPolygonOrientation.AxisPolygonOrientation.edge_bit T i s) (second_flag q) (third_flag q) n e @ ap negb second_positive).
Defined.
Definition fourth_positive : bit s (fourth_flag q)=true.
Proof.
  refine (complementary (AxisPolygonOrientation.AxisPolygonOrientation.corner_bit T i s) (third_flag q) (fourth_flag q) _ _ @ ap negb third_negative).
  - intro p. exact (false_ne_true (ap snd (equiv_inj lab p))).
  - exact (corner_read false q false @ (corner_read false q true)^).
Defined.
End Flag.
End FlagSquareWalk.
