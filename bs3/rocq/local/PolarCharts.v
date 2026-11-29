From HoTT Require Import Basics Types Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
From HoTT.Homotopy Require Import Join.
Require FlagSubcomplex SignedFlags AxisCharts DiagonalCharts ColoredCaps CapCoordinates CapEquator.
Require Import FlagCells.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolarCharts.
Module C:=ColoredCaps.ColoredCaps.
Module S:=SignedFlags.
Module K:=CapCoordinates.CapCoordinates.
Section Cells.
Context `{Univalence}.
Local Definition labels_contract (I B:Type):Contr {M:I->Type & forall i,M i<~>B} :=
 contr_equiv' _ (equiv_sig_coind (fun _:I=>Type) (fun _ N=>N<~>B))^-1.
Local Definition swap (j:S.Axis):{e:S.Axis<~>S.Axis & e S.x0=j}.
Proof.
 destruct j.
 - exact (equiv_idmap;1).
 - pose (f:=fun x=>match x with S.x0=>S.x1|S.x1=>S.x0|S.x2=>S.x2 end).
   assert (sq:f o f==idmap) by (intros [];reflexivity). exact (equiv_adjointify f f sq sq;1).
 - pose (f:=fun x=>match x with S.x0=>S.x2|S.x1=>S.x1|S.x2=>S.x0 end).
   assert (sq:f o f==idmap) by (intros [];reflexivity). exact (equiv_adjointify f f sq sq;1).
Defined.
Local Definition axis_property (I:Type)(L:I->Type)(i:I):=
 forall (di:DecidablePaths I)(ds:DecidablePaths (L i))(s:L i),
 Contr (flag_realization (FlagSubcomplex.flag_subcomplex (S.signed_axis_presentation I L)
 (@C.keep (L i) (S.signed_axis_presentation I L) (@AxisCharts.axis_color I di L i) ds s))).
Local Definition normalize_axis (I:Type)(e:S.Axis<~>I)(i:I)(h:e S.x0=i)(L:I->Type)
 (k:forall j,L j<~>Bool):axis_property I L i.
Proof.
 revert L k i h. induction I,e using equiv_induction. intros L k i h. destruct h.
 pose (A:={M:S.Axis->Type & forall j,M j<~>Bool}).
 pose (u:=@path_contr A (labels_contract _ _) (@exist (S.Axis->Type) (fun M=>forall j,M j<~>Bool) (fun _=>Bool) (fun _=>equiv_idmap)) (L;k)).
 refine (transport (fun w:A => axis_property S.Axis w.1 S.x0) u _).
 intros d b s. assert (p:d=K.axes_decidable) by apply path_ishprop. destruct p^.
 assert (q:b=decidable_paths_bool) by apply path_ishprop. destruct q^.
 exact (K.axis_disk s).
Defined.
Definition axis_disks (I:Type)(L:I->Type)(i:I)
 (a:merely (S.Axis<~>I))(k:merely (forall j,L j<~>Bool)):axis_property I L i.
Proof.
 strip_truncations. pose (u:=swap (a^-1 i)).
 exact (normalize_axis I (a oE u.1) i (ap a u.2 @ eisretr a i) L k).
Defined.

Local Definition joint_labels {I:Type}(L:I->Type)(a:merely (S.Axis<~>I))
 (h:forall i,merely (L i<~>Bool)):merely (forall i,L i<~>Bool).
Proof.
 strip_truncations. pose proof (h (a S.x0)) as h0. pose proof (h (a S.x1)) as h1.
 pose proof (h (a S.x2)) as h2. strip_truncations. apply tr. equiv_intro a j.
 destruct j;assumption.
Defined.
Local Definition signs_set {I:Type}(L:I->Type)(h:forall i,merely (L i<~>Bool))(i:I):IsHSet (L i).
Proof. simple refine (Trunc_rec _ (h i)). intro e. exact (istrunc_equiv_istrunc _ e^-1). Defined.
Local Definition vertex_set {I:Type} `{IsHSet I}(L:I->Type)(h:forall i,IsHSet (L i)):
 IsHSet (flag_vertex (S.signed_axis_presentation I L)).
Proof.
 unfold S.signed_axis_presentation,S.rv,S.Vertex,S.Edge,S.Face,S.other_axis. cbn;exact _.
Defined.
Local Definition sign_dec {A:Type}(h:merely (A<~>Bool)):DecidablePaths A.
Proof.
 assert (s:IsHSet A). { simple refine (Trunc_rec _ h). intro e. exact (istrunc_equiv_istrunc _ e^-1). }
 simple refine (Trunc_rec _ h). intro e. intros x y. destruct (dec (e x=e y)) as [p|n]; [left;exact (equiv_inj e p)|right;exact (n o ap e)].
Defined.
Definition axis_chart {I:Type} `{IsHSet I,DecidablePaths I}
 (L:I->Type)(i:I)(a:merely (S.Axis<~>I))(h:forall j,merely (L j<~>Bool)):
 S.signed_axis_sphere I L <~> Join (L i) (AxisCharts.axis_equator L i).
Proof.
 pose proof (signs_set L h i) as sl. pose proof (vertex_set L (signs_set L h)) as sv.
 pose (label:=AxisCharts.axis_color L i). pose (edge:=AxisCharts.axis_edge L i).
 refine (equiv_functor_join equiv_idmap (CapEquator.CapEquator.equator_equiv sv label edge) oE _).
 exact (@C.full_cap_chart _ _ sl (S.signed_axis_presentation I L) sv label edge (AxisCharts.axis_triangle L i)
    (sign_dec (h i)) (axis_disks I L i a (joint_labels L a h) _ _)).
Defined.
Local Definition diagonal_property (I P:Type)(L:I->Type)(k:forall i,L i<~>P) :=
 forall (fi:Finite I)(fp:Finite P) (inh:merely I)(other:forall m,merely (S.other_axis I m))
 (decP:DecidablePaths P)(s:P),
 Contr (flag_realization (FlagSubcomplex.flag_subcomplex (S.signed_axis_presentation I L)
   (@C.keep P (S.signed_axis_presentation I L)
   (@DiagonalCharts.diagonal_color _ I P fi fp inh other L (fun i=>k i)) decP s))).
Definition diagonal_disks {I P:Type}(L:I->Type)(k:forall i,L i<~>P)
 (a:merely (S.Axis<~>I))(b:merely (Bool<~>P)) : diagonal_property I P L k.
Proof.
 strip_truncations. revert L k. induction I,a using equiv_induction.
 induction P,b using equiv_induction. intros L k.
 pose (A:={M:S.Axis->Type & forall j,M j<~>Bool}).
 pose (u:=@path_contr A (labels_contract _ _) (@exist (S.Axis->Type) (fun M=>forall j,M j<~>Bool) (fun _=>Bool) (fun _=>equiv_idmap)) (L;k)).
 refine (transport (fun w:A=>diagonal_property S.Axis Bool w.1 w.2) u _).
 intros fi fb inh other decB s.
 assert (p:decB=decidable_paths_bool) by apply path_ishprop. destruct p^.
 exact (K.generic_diagonal_disk fi fb inh other s).
Defined.
Definition diagonal_chart {I P:Type} `{Finite I,Finite P}
 (inh:merely I)(other:forall m,merely (S.other_axis I m))(L:I->Type)(k:forall i,L i<~>P)
 (a:merely (S.Axis<~>I))(b:merely (Bool<~>P)):
 S.signed_axis_sphere I L <~> Join P (DiagonalCharts.equator inh other L (fun i=>k i)).
Proof.
 pose proof (vertex_set L (fun i=>istrunc_equiv_istrunc (n:=0) P (k i)^-1)) as sv.
 pose (label:=DiagonalCharts.diagonal_color inh other L (fun i=>k i)).
 pose (edge:=DiagonalCharts.diagonal_edge inh other L (fun i=>k i)).
 refine (equiv_functor_join equiv_idmap (CapEquator.CapEquator.equator_equiv sv label edge) oE _).
 exact (@C.full_cap_chart _ _ _ (S.signed_axis_presentation I L) sv label edge
    (DiagonalCharts.diagonal_triangle inh other L (fun i=>k i)) _
    (diagonal_disks L k a b _ _ inh other _)).
Defined.
End Cells.
Section Poles.
Context `{Univalence}.
Definition axis_chart_vertex {I:Type} `{IsHSet I,DecidablePaths I}
 (L:I->Type)(i:I)(a:merely (S.Axis<~>I))(h:forall j,merely (L j<~>Bool))
 (v:flag_vertex (S.signed_axis_presentation I L))(s:L i)(p:AxisCharts.axis_color L i v=inl s):
 axis_chart L i a h (C.flag_point _ v)=joinl s.
Proof.
 unfold axis_chart. refine (ap (equiv_functor_join equiv_idmap _) (y:=joinl s) _).
 exact (C.full_cap_chart_pole _ _ _ _ _ _ s v p).
Defined.
Definition axis_chart_corner {I:Type} `{IsHSet I,DecidablePaths I}
 (L:I->Type)(i:I)(a:merely (S.Axis<~>I))(h:forall j,merely (L j<~>Bool))(s:L i):
 axis_chart L i a h (C.flag_point (S.signed_axis_presentation I L) (inl (i;s)))=joinl s.
Proof.
 apply axis_chart_vertex. unfold AxisCharts.axis_color, AxisCharts.vertex_label.
 change ((match dec (i=i) with inl p=>inl (transport L p s)|inr _=>inr tt end)=inl s).
 destruct (dec (i=i)) as [p|n]. 2:destruct (n idpath).
 exact (ap (fun r:i=i=>inl (transport L r s)) (path_ishprop p idpath)).
Defined.
Definition diagonal_chart_vertex {I P:Type} `{Finite I,Finite P}
 (inh:merely I)(other:forall m,merely (S.other_axis I m))(L:I->Type)(k:forall i,L i<~>P)
 (a:merely (S.Axis<~>I))(b:merely (Bool<~>P))(s:P)(v:flag_vertex (S.signed_axis_presentation I L))
 (p:DiagonalCharts.diagonal_color inh other L (fun i=>k i) v=inl s):
 diagonal_chart inh other L k a b (C.flag_point _ v)=joinl s.
Proof.
 unfold diagonal_chart. refine (ap (equiv_functor_join equiv_idmap _) (y:=joinl s) _).
 exact (C.full_cap_chart_pole _ _ _ _ _ _ s v p).
Defined.
Definition diagonal_chart_center {I P:Type} `{Finite I,Finite P}
 (inh:merely I)(other:forall m,merely (S.other_axis I m))(L:I->Type)(k:forall i,L i<~>P)
 (a:merely (S.Axis<~>I))(b:merely (Bool<~>P))(s:P):
 diagonal_chart inh other L k a b (C.flag_point (S.signed_axis_presentation I L) (inr (inr (fun i=>(k i)^-1 s))))=joinl s.
Proof.
 apply diagonal_chart_vertex. unfold DiagonalCharts.diagonal_color,DiagonalCharts.face_color,DiagonalCharts.consensus.
 destruct (DiagonalCharts.test inh (fun i=>k i ((k i)^-1 s))) as [[t r]|n].
 - apply (ap inl). simple refine (Trunc_rec _ inh). intro i. exact ((r i)^ @ eisretr (k i) s).
 - destruct (n (s;fun i=>eisretr (k i) s)).
Defined.
End Poles.
Module R:=AxisCharts.RotatingChart.R.
Module W:=AxisCharts.RotatingChart.W.
Module D:=DiagonalCharts.RotatingDiagonal.
Local Definition three `{Univalence}(T:R.base):merely (S.Axis<~>R.axes T).
Proof.
 destruct T as [T p]. strip_truncations. destruct p.
 exact (tr (R.axes_at_origin^-1 oE S.three_axes^-1)).
Defined.
Definition coordinate_poles `{Univalence}(T:R.base)(i:R.axes T):
 W.sphere T <~> Join (R.signs T i) (AxisCharts.RotatingChart.equator T i) :=
 @axis_chart _ (R.axes T) (AxisCharts.RotatingChart.are_axes T) (AxisCharts.RotatingChart.axes_decidable T)
   (R.signs T) i (three T) (W.sign_chart T).
Local Definition two_poles `{Univalence}(T:R.base)(d:D.M.diagonals T):
 merely (Bool<~>D.poles T d).
Proof. destruct T as [T p]. revert d. strip_truncations. destruct p. intro d.
 exact (tr (D.pole_chart d)^-1%equiv).
Defined.
Local Opaque D.finite_axes D.finite_poles D.side_at D.axes_inhabited D.others_exist D.poles.
Definition diagonal_poles `{Univalence}(T:R.base)(d:D.M.diagonals T):
 W.sphere T <~> Join (D.poles T d) (D.equatorial_polygon T d).
Proof.
 unfold D.equatorial_polygon. lazymatch goal with
 | |- _ <~> Join _ (@DiagonalCharts.equator ?fe ?I ?P ?fi ?fp ?inh ?other ?L ?f) =>
    exact (@diagonal_chart H I P fi fp inh other L
      (fun i=>Build_Equiv _ _ (f i) (equiv_isequiv (@D.orientation_at_vertex fe T d i)))
      (three T) (two_poles T d))
 end.
Defined.
End PolarCharts.
