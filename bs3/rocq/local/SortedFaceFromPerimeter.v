From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedPhysicalComparison SortedFaceCorner SortedFacePasting ChamberPerimeterReads ChamberCornerGluing.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedFaceFromPerimeter.
Module C:=ColoredCaps.ColoredCaps.
Module G:=CapGluing.CapGluing.
Module T:=FlagTrianglePerimeter.FlagTrianglePerimeter.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module W:=ChamberCirclePaths.ChamberCirclePaths.
Module R:=ChamberPerimeterReads.ChamberPerimeterReads.
Module FP:=SortedFacePasting.SortedFacePasting.
Import ThreeRaySegments.ThreeRaySegments.
Section Comparison.
Context `{Univalence}{I S N A D:Type}(L:I->Type){hS:IsHSet S}{hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(one:IsTrunc 1 (FlagCells.flag_graph P))
 (lab:flag_vertex P->cap_label S)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t)))
                         (lab(flag_tgt P(flag_last P t))))
 (c:flag_vertex P->labels N A D)(adj:forall j,adjacent(c(flag_src P j))(c(flag_tgt P j)))
 (pole:S->A+D)(ok:forall s v,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (pole s) (c(C.erase lab s v))).
Local Notation K:=(C.sorted P lab edge face).
Local Notation peq:=(C.sorted_eq P hv lab edge face).
Local Notation l:=(C.vl P lab).
Local Notation r:=(C.vr P lab edge).
Local Notation X:=(C.disk lab).
Local Notation Z:=(C.disk (C.elab P lab)).
Local Notation a:=(C.al P lab).
Local Notation b:=(C.ar P lab edge).
Local Notation fs:=(C.pole_faces P lab edge face).
Local Notation u:=(C.ta P lab edge face).
Local Notation v:=(C.tb P lab edge face).
Local Notation w:=(C.tc P lab edge face).
Local Notation p:=(C.p01 P lab edge face).
Local Notation q:=(C.p12 P lab edge face).
Local Notation t:=(C.p23 P lab edge face).
Local Notation bd:=(G.cap_boundary l r X Z a b fs u v w p q t).
Local Notation rawrad:=(SortedPhysicalRadii.SortedPhysicalRadii.radial L lab edge face c adj pole ok).
Local Notation inc:=(G.include_cap_graph l r X Z a b).
Local Notation forget:=(SortedFlagGraph.SortedFlagGraph.forget L lab edge face).
Local Notation f:=(ThreeRayFlagMap.ThreeRayFlagMap.graph L c adj).
Local Notation rel:=(FlagDrawingRelabel.FlagDrawingRelabel.boundary peq).
Local Notation nodes:=(SortedFlagGraph.SortedFlagGraph.agrees L hv lab edge face).
Local Notation trim:=(CapIncidenceLabels.CapIncidenceLabels.sorted_triangle L hv lab edge face).
Local Notation im:=(G.boundary_image l r X Z a b fs u v w p q t).
Local Notation ctr:=(fun s=>@joinr N (Join A D) (ThreeRayConeData.ThreeRayConeData.angle(pole s))).
Local Notation low:=T.low.
Local Notation co:=(@coeq _ _ (flag_src P) (flag_tgt P)).
Local Notation full:=(B.full (flag_src P) (flag_tgt P) T.src T.tgt).
Local Notation radius:=(B.radius (flag_src P) (flag_tgt P) c adj T.src T.tgt).
Local Notation allowed:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Context (name:flag_triangle P->S)(e:forall s (k:fs s),name k.1=s)
 (section:forall k z,f(FlagCells.boundary_loop P(k,z))=ctr(name k)).
Definition faces (k:flag_triangle K):ctr(name(transport flag_triangle peq k))=ctr k.1:=
 ap (ctr o name) (trim k) @ ap ctr (e k.1 k.2).
Section Triangle.
Context (s:S)(k:fs s).
Let old:=flag_src P (flag_first P k.1).
Let new:=(C.all_labels lab)(G.number_seed X s (G.start l (a s) (u s k))).
Context (b0 b1:full)(eq:b0.1=b1.1)
 (accept:forall v,allowed (pole s) (c(b0.1.1 v)))(accept':forall v,allowed (pole(name k.1)) (c(b1.1.1 v)))
 (r0:forall z,b0.2.1(T.tour z)=forget(inc s(bd s(k,z))))
 (r1:forall z,b1.2.1(T.tour z)=FlagCells.boundary_loop P (k.1,z))
 (start0:{i:b0.1.1 low=new & r0 Circle.base=b0.2.2.1 low @ ap co i})
 (start1:{i:b1.1.1 low=old & r1 Circle.base=b1.2.2.1 low @ ap co i})
 (val0:forall z,ap f (r0 z) @ rawrad s (bd s(k,z))=radius b0 (pole s) accept (T.tour z))
 (val1:forall z,ap f (r1 z) @ section k.1 z=radius b1 (pole(name k.1)) accept' (T.tour z)).
Let h:=B.route (flag_src P) (flag_tgt P) T.src T.tgt b0 b1 eq.
Let letters z:=ap10 (ap (B.observer (flag_src P) (flag_tgt P) T.src T.tgt) h) (T.tour z).
Let trace z:=W.route (r0 z) (letters z) (r1 z).
Let reads z:ap f (trace z) @ (section k.1 z @ ap ctr (e s k))=rawrad s (bd s(k,z)).
Proof.
 apply (W.pastes f (r0 z) (letters z) (r1 z) _ _ _ _ _ (val0 z) (val1 z)).
 refine (whiskerL _ (whiskerL _ (ap_compose pole (fun w=>@joinr N (Join A D) (ThreeRayConeData.ThreeRayConeData.angle w)) (e s k))) @ _).
 exact (W.centered (flag_src P) (flag_tgt P) c adj b0 b1 h _ _ (ap pole (e s k)) accept accept' (T.tour z)).
Defined.
Local Opaque C.ta C.tb C.tc C.p01 C.p12 C.p23 C.all_labels C.sorted_eq C.vl C.vr C.al C.ar C.elab C.pole_faces.
Local Opaque G.boundary_image FlagDrawingRelabel.FlagDrawingRelabel.boundary SortedFlagGraph.SortedFlagGraph.agrees.
Local Strategy expand [SortedFlagGraph.SortedFlagGraph.forget G.include_cap_graph G.cap_boundary G.cap_presentation FlagCells.boundary_loop].
Definition proves (z:Circle):
 (ap f (rel (s;k) z) @ section (transport flag_triangle peq (s;k)) z) @ faces (s;k) =
 ap f (nodes (FlagCells.boundary_loop K((s;k),z))) @ (ap (f o forget) (im s k z) @ rawrad s (bd s(k,z))).
Proof.
 pose (first:=ChamberCornerGluing.ChamberCornerGluing.finish (flag_src P) (flag_tgt P) b0 b1 h start0.1 start1.1
   (r0 Circle.base) (r1 Circle.base) start0.2 start1.2 _ (SortedFaceCorner.SortedFaceCorner.starts L lab edge face hv s k)).
 refine (_ @ whiskerL _ (whiskerR (ap_compose forget f (im s k z))^ _)).
 refine (FP.from_corner (transport flag_triangle peq) f (fun t z=>FlagCells.boundary_loop P(t,z)) (ctr o name)
   section (fun k:flag_triangle K=>k.2.1) trim (fun k=>ctr k.1) (fun k=>ap ctr (e k.1 k.2))
   (fun k z=>FlagGraphRelabel.FlagGraphRelabel.relabel peq (FlagCells.boundary_loop K(k,z)))
   (fun k z=>forget(inc k.1 (bd k.1(k.2,z)))) (fun k z=>forget(FlagCells.boundary_loop K(k,z)))
   rel (fun k z=>nodes(FlagCells.boundary_loop K(k,z))) (fun k z=>ap forget(im k.1 k.2 z)) (fun k z=>rawrad k.1 (bd k.1(k.2,z)))
   one (s;k) trace _ reads z).
 unfold FP.get_path,trace,letters.
 let t:=type of first in lazymatch t with @paths (@paths ?fa ?fx ?fy) ?fp ?fq=>
 lazymatch goal with |- @paths (@paths ?ga ?gx ?gy) ?gp ?gq=>
 unify fa ga; unify fx gx; unify fy gy; unify fq gq;
 let rec args x y:=lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>
 args f g; first [constr_eq a b|unify a b] end|_=>idtac end in args fp gp end end.
Local Opaque W.route.
 exact first.
Defined.
End Triangle.
End Comparison.
End SortedFaceFromPerimeter.