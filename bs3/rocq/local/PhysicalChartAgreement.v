From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedPhysicalComparison SortedChartCriterion CapComparisonVertex.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PhysicalChartAgreement.




Import ThreeRaySegments.ThreeRaySegments.
Section Chart.
Context `{Univalence}{I S N A D:Type}(L:I->Type){hS:IsHSet S}{hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(one:IsTrunc 1 (FlagCells.flag_graph P))
 (lab:flag_vertex P->cap_label S)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t)))
                         (lab(flag_tgt P(flag_last P t))))
 (c:flag_vertex P->labels N A D)(adj:forall j,adjacent(c(flag_src P j))(c(flag_tgt P j)))
 (pole:S->A+D)(ok:forall s v,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (pole s) (c(ColoredCaps.ColoredCaps.erase lab s v))).
Local Notation K:=(ColoredCaps.ColoredCaps.sorted P lab edge face).
Local Notation peq:=(ColoredCaps.ColoredCaps.sorted_eq P hv lab edge face).
Local Notation elab:=(ColoredCaps.ColoredCaps.elab P lab).
Local Notation l:=(ColoredCaps.ColoredCaps.vl P lab).
Local Notation r:=(ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation X:=(ColoredCaps.ColoredCaps.disk lab).
Local Notation Z:=(ColoredCaps.ColoredCaps.disk elab).
Local Notation a:=(ColoredCaps.ColoredCaps.al P lab).
Local Notation b:=(ColoredCaps.ColoredCaps.ar P lab edge).
Local Notation fs:=(ColoredCaps.ColoredCaps.pole_faces P lab edge face).
Local Notation see:=(SortedPhysicalRadii.SortedPhysicalRadii.graph L lab edge face c adj).
Local Notation center:=(fun s=>@joinr N (Join A D) (ThreeRayConeData.ThreeRayConeData.angle (pole s))).
Local Notation rs:=(SortedPhysicalRadii.SortedPhysicalRadii.radial L lab edge face c adj pole ok).
Local Notation u:=(ColoredCaps.ColoredCaps.ta P lab edge face).
Local Notation v:=(ColoredCaps.ColoredCaps.tb P lab edge face).
Local Notation w:=(ColoredCaps.ColoredCaps.tc P lab edge face).
Local Notation p:=(ColoredCaps.ColoredCaps.p01 P lab edge face).
Local Notation q:=(ColoredCaps.ColoredCaps.p12 P lab edge face).
Local Notation t:=(ColoredCaps.ColoredCaps.p23 P lab edge face).
Local Notation bd:=(CapGluing.CapGluing.cap_boundary l r X Z a b fs u v w p q t).
Local Notation index:=(CapExplicitFlags.CapExplicitFlags.reindex l r X Z a b fs u v w p q t).
Local Notation raw:=(RawPolarDrawing.RawPolarDrawing.drawing l r X Z a b fs bd see center rs).
Local Notation orbit:=(ThreeRayFlagMap.ThreeRayFlagMap.graph L c adj).
Local Notation verts:=(ColoredCaps.ColoredCaps.sorted_vertices P hv lab edge face). 
Local Notation path:=(CapGluing.CapGluing.boundary_image l r X Z a b fs u v w p q t).
Local Notation rel:=(FlagDrawingRelabel.FlagDrawingRelabel.boundary peq).
Local Notation forgets:=(SortedFlagGraph.SortedFlagGraph.agrees L hv lab edge face).
Let nodes x:=ap orbit (forgets x).
Context (dest:flag_triangle P->space N A D)
 (radius:forall k z,orbit(FlagCells.boundary_loop P(k,z))=dest k).
Let physical:=GluedPolarDrawings.GluedPolarDrawings.filling (FlagCells.boundary_loop P) orbit dest radius.
Context (faces:forall k:flag_triangle K,dest(transport flag_triangle peq k)=center k.1).
Local Notation boundary_condition:=(SortedPhysicalComparison.SortedPhysicalComparison.boundary_condition
 L hv lab edge face c adj pole ok dest radius faces).
Context (compat:boundary_condition).
Local Notation pre:=(SortedPhysicalComparison.SortedPhysicalComparison.pre L hv lab edge face c adj pole ok dest radius faces compat).
Local Notation pr_node:=(SortedPhysicalComparison.SortedPhysicalComparison.pre_node L hv lab edge face c adj pole ok dest radius faces compat).
Context (post:Join S (Coeq l r)->space N A D)(at_pole:forall s,center s=post(joinl s)).
Local Notation rim:=(SortedRimGeometry.SortedRimGeometry.rim l r X Z a b).
Context (h:forall z,see(rim z)=post(joinr z)).
Local Notation meridians:=(SortedChartCriterion.SortedChartCriterion.meridians L lab edge face c adj pole ok post at_pole h).
Context (m:meridians).
Local Notation sub:=(SortedChartCriterion.SortedChartCriterion.on_sorted L hv one lab edge face c adj pole ok post at_pole h m).
Local Notation sub_node:=(SortedChartCriterion.SortedChartCriterion.on_sorted_node L hv one lab edge face c adj pole ok post at_pole h m).
Let flat:=CapCellChart.CapCellChart.attach_chart l r X Z a b fs bd o index.
Local Notation chart:=(SignedExplicitDisks.SignedExplicitDisks.chart L hv lab edge face).
Definition compare:physical==post o chart:=MarkedDrawingRelabel.MarkedDrawingRelabel.compare
 peq physical flat post (raw o index) pre sub.
Definition at_vertex (x:ColoredCaps.ColoredCaps.zero lab):compare(ColoredCaps.ColoredCaps.flag_point P x.1) @
 ap post (CapComparisonVertex.CapComparisonVertex.on_equator L hv lab edge face x)=h(coeq x).
Proof.
 refine (MarkedDrawingRelabel.MarkedDrawingRelabel.at_node peq physical flat post (raw o index) pre sub (inl x)
   x.1 (verts.2 (inl x)) 1 (pr_node (inl x) @ (concat_p1 _)^) @ _).
 exact (concat_1p _ @ sub_node x).
Defined.
End Chart.
End PhysicalChartAgreement.
