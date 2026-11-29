From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require Import SignedFlags ChartMonodromy AxisCharts EquatorSignChange PolygonTourTransport.
Require FlagSquareArc FlagNormalReversal FlagNormalChart SquareSemicircles.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareFlagNormalization.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Local Definition move_south {J C:Type} (a:C->C) {j k:J->C} (h:j==k) {n s:J}
  (b:a (k n)=k s) : a (j n)=j s := (ap a (h n) @ b) @ (h s)^.
Local Definition move_halves {J C:Type} (a:C->C) (arc:forall y,y=a y)
    {j k:J->C} (h:j==k) {n s:J} (b:a (k n)=k s) (p:n=s)
    (v:arc (k n) @ b = ap k p) :
  arc (j n) @ move_south a h b = ap j p.
Proof.
  unfold move_south. refine (_ @ (ap_homotopic h p)^).
  pose proof (concat_Ap (f:=idmap) (g:=a) arc (h n)) as e. rewrite ap_idmap in e.
  refine ((concat_pp_p (arc (j n)) (ap a (h n) @ b) (h s)^)^ @ _).
  apply (ap (fun z => z @ (h s)^)).
  exact ((concat_pp_p _ _ _)^ @ ap (fun z => z @ b) e^ @ concat_pp_p _ _ _ @ ap (concat (h n)) v).
Defined.
Local Definition cancel_at_node {X:Type} {u v z y:X} (p:u=v) (q:v=z) (r:z=y) :
  ((p @ q) @ r) @ (r^ @ q^)=p.
Proof. destruct r,q. hott_simpl. Defined.
Section Flag.
Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
Local Existing Instance RotatingChart.are_axes.
Local Existing Instance RotatingChart.axes_decidable.
Local Notation P := (R.signs T i).
Local Notation z := (SquareSemicircles.SquareSemicircles.labels T).
Local Notation Z := (z i).
Local Notation G := (SquareSemicircles.SquareSemicircles.graph T i).
Local Notation sub := (EquatorSignChange.sub i z).
Local Notation a := (coordinate_equator_flip i (R.signs T) (W.sign_chart T)).
Local Notation rev := (SquareSemicircles.SquareSemicircles.reversal T i).
Local Notation walk := (SquareSemicircles.SquareSemicircles.signed_walk T i).
Local Definition subdivision (x:G) : sub (rev x)=a (sub x) :=
  (square_subdivision_reversal i (R.signs T) (W.sign_chart T) x)^.
Definition actual_arc := subdivided_walk Z sub rev a subdivision walk.
Local Notation read := (FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Local Notation relabel := (FlagSquareArc.FlagSquareArc.recode T i d).
Local Notation small := ((FlagNormalChart.FlagNormalChart.subdivision_join Bool P)^-1).
Local Definition coord : Join Bool P->RotatingChart.equator T i := sub o relabel o small.
Local Opaque EquatorPolygon.axis_equator_subdivision FlagNormalChart.FlagNormalChart.edges FlagNormalChart.FlagNormalChart.nodes.
Local Opaque FlagNormalChart.FlagNormalChart.subdivision_join.
Local Definition bridge (x:Join Bool P) : read x=coord x :=
  ap10_equiv (FlagNormalReversal.FlagNormalReversal.sub_choice T i _ _ _ _) _.
Local Definition node : G := coeq (inr (FlagNormalChart.FlagNormalChart.normal_side T i d true)).
Local Definition endpoint : FlagNormalChart.FlagNormalChart.nodes T i d (inr (inl false))=FlagSquareArc.FlagSquareArc.end_node T i d :=
  (FlagNormalReversal.FlagNormalReversal.node_commutes T i d (inr (inl true)))^.
Local Definition south_coord : a (coord (joinl true))=coord (joinl false) :=
  (subdivision node)^ @ (ap sub (ap coeq endpoint))^.
Local Definition draw (p:P) :
  ap coord (jglue true (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i p) @ (jglue false (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i p))^) =
  ap sub (FlagSquareArc.FlagSquareArc.normal_four_darts T i p d).
Proof.
  Local Transparent FlagNormalChart.FlagNormalChart.subdivision_join.
  set (q:=AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i p). unfold coord, FlagSquareArc.FlagSquareArc.normal_four_darts.
  rewrite (ap_compose small (sub o relabel)), (ap_compose relabel sub).
  change (ap sub (ap relabel (ap (FlagNormalChart.FlagNormalChart.subdivide Bool P) (jglue true q @ (jglue false q)^))) =
    ap sub (ap relabel (FlagNormalChart.FlagNormalChart.ascend Bool P true q @ (FlagNormalChart.FlagNormalChart.ascend Bool P false q)^))).
  apply ap, ap. rewrite ap_pp, ap_V. unfold FlagNormalChart.FlagNormalChart.subdivide. rewrite !Join_rec_beta_jglue. reflexivity.
Defined.
Local Definition half_coord (p:P) :
  actual_arc p (coord (joinl true)) @ south_coord =
    ap coord (jglue true (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i p) @ (jglue false (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i p))^).
Proof.
  refine (_ @ (draw p)^).
  change (subdivided_walk Z sub rev a subdivision walk p (sub node) @ south_coord =
    ap sub (FlagSquareArc.FlagSquareArc.normal_four_darts T i p d)).
  rewrite (PolygonTourTransport.at_node Z sub rev a subdivision walk p node).
  rewrite (FlagSquareArc.FlagSquareArc.flagged_square_half T i p d endpoint), ap_pp. apply cancel_at_node.
Defined.
Definition south : a (read (joinl true))=read (joinl false) := move_south a bridge south_coord.
Definition halves (p:P) : actual_arc p (read (joinl true)) @ south =
  ap read (jglue true (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i p) @ (jglue false (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i p))^).
Proof. exact (move_halves a (actual_arc p) bridge south_coord _ (half_coord p)). Defined.
End Flag.
End SquareFlagNormalization.
