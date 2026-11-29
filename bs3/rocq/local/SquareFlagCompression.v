From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import EquatorPolygon AxisCharts.
Require FlagNormalChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareFlagCompression.
Local Notation rotation := FlagNormalChart.FlagNormalChart.R.base.
Local Notation axes := FlagNormalChart.FlagNormalChart.R.axes.
Local Notation signs := FlagNormalChart.FlagNormalChart.R.signs.
Local Notation diagonals := FlagNormalChart.FlagNormalChart.M.diagonals.
Section Flag.
Context `{Univalence} (T:rotation)(i:axes T)(d:diagonals T).
Local Notation V := (signs T i).
Local Notation L := (signs T).
Local Notation F := (FlagNormalChart.FlagNormalChart.f Bool V).
Local Notation G := (FlagNormalChart.FlagNormalChart.g Bool V).
Local Notation nodes := (FlagNormalChart.FlagNormalChart.nodes T i d).
Local Notation edges := (FlagNormalChart.FlagNormalChart.edges T i d).
Local Notation src := (FlagNormalChart.FlagNormalChart.source_square T i d).
Local Notation tgt := (FlagNormalChart.FlagNormalChart.target_square T i d).
Local Notation small := (FlagNormalChart.FlagNormalChart.subdivision_join Bool V).
Local Notation j := (FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Local Definition sub := ltac:(let chart:=eval cbv beta iota zeta delta [FlagNormalChart.FlagNormalChart.axis_flag_equator] in j in
  lazymatch chart with context [@EquatorPolygon.axis_equator_subdivision ?u ?I ?hs ?dc ?l ?hl ?k] =>
     exact (@EquatorPolygon.axis_equator_subdivision u I hs dc l hl k) end).
Local Opaque EquatorPolygon.axis_equator_subdivision FlagNormalChart.FlagNormalChart.subdivision_join
  FlagNormalChart.FlagNormalChart.edges FlagNormalChart.FlagNormalChart.nodes.
Local Definition relabel := equiv_functor_coeq' edges nodes src tgt.
Definition on_graph := small oE relabel^-1.
Definition inverse_subdivision y : j^-1 (sub y) = on_graph y :=
  ap on_graph (eissect sub y).
Definition on_labels y : on_graph (relabel y)=small y :=
  ap small (eissect relabel y).
Definition at_corner (b:Bool)(s:V):
  on_graph (coeq (inl (FlagNormalChart.FlagNormalChart.corners T i d (b,s))))=joinr s :=
  on_labels (coeq (inl (b,s))).
Definition at_normal (b:Bool):
  on_graph (coeq (inr (FlagNormalChart.FlagNormalChart.sides T i d (inl b))))=joinl b :=
  on_labels (coeq (inr (inl b))).
Definition at_diagonal (s:V):
  on_graph (coeq (inr (FlagNormalChart.FlagNormalChart.sides T i d (inr s))))=joinr s :=
  on_labels (coeq (inr (inr s))).
Definition dart (u:(Bool*V)*Bool):
 ap (on_graph o relabel) (cglue u) @ on_labels (coeq (G u)) =
  on_labels (coeq (F u)) @ FlagNormalChart.FlagNormalChart.collapse_edge Bool V u :=
  concat_Ap on_labels (cglue u) @ whiskerL _
    (@Coeq_rec_beta_cglue _ _ F G _ _ (FlagNormalChart.FlagNormalChart.collapse_edge Bool V) u).
Definition corner_sign (b:Bool)(s:V): let c:=FlagNormalChart.FlagNormalChart.corners T i d (b,s) in
 FlagNormalChart.FlagNormalChart.diagonal_transfer T d i c.1.1 s=c.2 := 1.
Definition diagonal_side_sign (s:V)(k:SignedFlags.other_axis (axes T) i) :
 FlagNormalChart.FlagNormalChart.sides T i d (inr s) k =
   FlagNormalChart.FlagNormalChart.diagonal_transfer T d i k.1 s := 1.
End Flag.
End SquareFlagCompression.
