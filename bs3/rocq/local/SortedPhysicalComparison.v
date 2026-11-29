From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedPhysicalRadii MarkedDrawingRelabel RawDrawingReindex GluedPolarDrawings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedPhysicalComparison.
Module C:=ColoredCaps.ColoredCaps.
Module G:=CapGluing.CapGluing.

Module Draw:=SortedPhysicalRadii.SortedPhysicalRadii.
Import ThreeRaySegments.ThreeRaySegments.
Section Chart.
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
Local Notation elab:=(C.elab P lab).
Local Notation l:=(C.vl P lab).
Local Notation r:=(C.vr P lab edge).
Local Notation X:=(C.disk lab).
Local Notation Z:=(C.disk elab).
Local Notation a:=(C.al P lab).
Local Notation b:=(C.ar P lab edge).
Local Notation fs:=(C.pole_faces P lab edge face).
Local Notation see:=(Draw.graph L lab edge face c adj).
Local Notation center:=(fun s=>@joinr N (Join A D) (ThreeRayConeData.ThreeRayConeData.angle (pole s))).
Local Notation rs:=(Draw.radial L lab edge face c adj pole ok).
Local Notation u:=(C.ta P lab edge face).
Local Notation v:=(C.tb P lab edge face).
Local Notation w:=(C.tc P lab edge face).
Local Notation p:=(C.p01 P lab edge face).
Local Notation q:=(C.p12 P lab edge face).
Local Notation t:=(C.p23 P lab edge face).
Local Notation bd:=(G.cap_boundary l r X Z a b fs u v w p q t).
Local Notation index:=(CapExplicitFlags.CapExplicitFlags.reindex l r X Z a b fs u v w p q t).
Local Notation raw:=(RawPolarDrawing.RawPolarDrawing.drawing l r X Z a b fs bd see center rs).
Local Notation orbit:=(ThreeRayFlagMap.ThreeRayFlagMap.graph L c adj).
Local Notation verts:=(C.sorted_vertices P hv lab edge face). 
Local Notation path:=(G.boundary_image l r X Z a b fs u v w p q t).
Local Notation rel:=(FlagDrawingRelabel.FlagDrawingRelabel.boundary peq).
Local Notation forgets:=(SortedFlagGraph.SortedFlagGraph.agrees L hv lab edge face).
Let nodes x:=ap orbit (forgets x).
Context (dest:flag_triangle P->space N A D)
 (radius:forall k z,orbit(FlagCells.boundary_loop P(k,z))=dest k).
Let physical:=GluedPolarDrawings.GluedPolarDrawings.filling (FlagCells.boundary_loop P) orbit dest radius.
Context (faces:forall k:flag_triangle K,dest(transport flag_triangle peq k)=center k.1).
Definition boundary_condition:=forall (s:S)(k:fs s)(z:Circle),
 (ap orbit (rel (s;k) z) @ radius (transport flag_triangle peq (s;k)) z) @ faces (s;k)=
 nodes (FlagCells.boundary_loop K ((s;k),z)) @ (ap see (path s k z) @ rs s (bd s (k,z))).
Context (compatible_faces:boundary_condition).
Local Notation arc:=(RawDrawingReindex.RawDrawingReindex.arc l r X Z a b fs u v w p q t).
Local Notation beta:=(RawDrawingReindex.RawDrawingReindex.beta l r X Z a b fs u v w p q t).
Let radii (k:flag_triangle K)(z:Circle):
 (ap orbit (rel k z) @ radius (transport flag_triangle peq k) z) @ faces k=
 nodes (FlagCells.boundary_loop K (k,z)) @ ap raw (arc k z).
Proof.
 destruct k as [s k]. exact (compatible_faces s k z @ whiskerL _
   (RawDrawingReindex.RawDrawingReindex.evaluates l r X Z a b fs u v w p q t see center rs (s;k) z)^).
Defined.
Local Notation certificate:=(FlagDrawingRelabel.FlagDrawingRelabel.comparison peq orbit dest radius
 index raw _ _ (fun _=>1) (fun _=>1) arc beta nodes faces radii).
Definition pre:=certificate.1.
Definition pre_node (x:flag_vertex K):pre(C.flag_point K x)=ap physical
 (FlagDrawingBack.FlagDrawingBack.forward_point peq x _ (verts.2 x)).
Proof.
 refine (certificate.2 (coeq x) @ concat_p1 _ @ _).
 refine (whiskerL _ (ap (ap orbit) (SortedFlagGraph.SortedFlagGraph.at_vertex L hv lab edge face x)) @ _).
 exact (MarkedDrawingRelabel.MarkedDrawingRelabel.node_image peq physical x _ (verts.2 x)).
Defined.
End Chart.
End SortedPhysicalComparison.
