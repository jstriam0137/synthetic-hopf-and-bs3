From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells Hemisphere.
Require MarkedCapCoordinates CapComparisonVertex SwappedRayGauge.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitVertexCoordinates.
Module C:=MarkedCapCoordinates.MarkedCapCoordinates.
Module M:=MarkedCoordinateMaps.MarkedCoordinateMaps.
Module R:=MarkedAngularReading.MarkedAngularReading.
Section Reindex.
Context {X S Q D A:Type}(raw:X->Join S Q)(p:Q->D)(j:Join Bool A<~>D).
Let outer:=functor_join (idmap:S->S) p.
Let read:=functor_join (idmap:S->S) j^-1.
Definition at_node (b:Bool){x y:X}(loc:x=y){q:Q}(beta:raw x=joinr q){d:D}(v:p q=d)(k:d=j(joinl b)):
 ap read ((ap outer (ap raw loc^ @ beta) @ ap joinr v) @ ap joinr k) @ ap joinr (eissect j (joinl b))
 = ap (read o (outer o raw)) loc^ @ (ap read (ap outer beta @ ap joinr v) @
    ap joinr (ap j^-1 k @ eissect j (joinl b))).
Proof.
 destruct loc. cbn [ap inverse]. rewrite !concat_1p.
 rewrite (ap_pp read (ap outer beta @ ap joinr v) (ap joinr k)).
 rewrite SwappedRayGauge.SwappedRayGauge.ap_on_joinr, concat_pp_p. apply whiskerL.
 exact (ap_pp (@joinr S (Join Bool A)) (ap j^-1 k) (eissect j (joinl b)))^.
Defined.
End Reindex.
Section Flags.
Context `{Univalence}{I S A:Type}`{IsHSet S}(L:I->Type).
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P (flag_first P t))) (lab(flag_tgt P (flag_first P t)))
                         (lab(flag_tgt P (flag_last P t)))).
Let poly:=CapEquator.CapEquator.equator_equiv hv lab edge.
Let raw:=SignedExplicitDisks.SignedExplicitDisks.chart L hv lab edge face.
Let post:=functor_join (idmap:S->S) poly.
Let draw:=ColoredCaps.ColoredCaps.flag_point P.
Context (j:Join Bool A<~>equator_graph lab)(v:Bool->equator_nodes lab)(physical:Bool->flag_vertex P)
 (located:forall b,(v b).1=physical b)(angle:forall b,gq(v b)=j(joinl b)).
Let src:=draw o physical.
Let at_equator b:=CapComparisonVertex.CapComparisonVertex.on_equator L hv lab edge face (v b).
Let at_polygon b:=CapComparisonVertex.CapComparisonVertex.on_polygon L hv lab edge face (v b).
Let vertex (b:Bool):raw(src b)=joinr(coeq(v b)):=ap raw (ap draw (located b))^ @ at_equator b.
Let label b:=CapEquatorBeta.CapEquatorBeta.equator_graph_vertex hv lab edge (v b).
Definition marked:=@C.marked_cap _ _ _ _ _ src raw poly j (fun b=>coeq(v b)) vertex (fun b=>gq(v b)) label angle.
Definition cell:=@C.marked_cell _ _ _ _ _ src raw poly j (fun b=>coeq(v b)) vertex (fun b=>gq(v b)) label angle.
Definition cell_coordinates:=C.polygon_coordinates raw poly j (fun b=>coeq(v b)) vertex (fun b=>gq(v b)) label angle.
Let read:=functor_join (idmap:S->S) j^-1.
Definition physical_ray (b:Bool):read(post(raw(src b)))=joinr(joinl b):=
 ap (read o (post o raw)) (ap draw (located b))^ @
 (ap read (at_polygon b) @ ap joinr (ap j^-1 (angle b) @ eissect j (joinl b))).
Definition on_marks (b:Bool):(R.read j marked).2 b=physical_ray b:=
 at_node raw poly j b (ap draw (located b)) (at_equator b) (label b) (angle b).
End Flags.
End ExplicitVertexCoordinates.
