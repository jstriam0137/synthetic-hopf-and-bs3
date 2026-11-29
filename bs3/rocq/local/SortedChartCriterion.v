From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedPhysicalRadii RawChartFromRim SignedExplicitDisks.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedChartCriterion.
Module C:=ColoredCaps.ColoredCaps.
Module G:=CapGluing.CapGluing.
Module Rim:=SortedRimGeometry.SortedRimGeometry.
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
Local Notation rim:=(Rim.rim l r X Z a b).
Local Notation part s:=(G.embed_equator l r (a s) (b s)).
Local Notation included:=(Rim.included l r X Z a b).
Local Notation u:=(C.ta P lab edge face).
Local Notation v:=(C.tb P lab edge face).
Local Notation w:=(C.tc P lab edge face).
Local Notation p:=(C.p01 P lab edge face).
Local Notation q:=(C.p12 P lab edge face).
Local Notation t:=(C.p23 P lab edge face).
Local Notation bd:=(G.cap_boundary l r X Z a b fs u v w p q t).
Let origin:=CapExplicitFlags.CapExplicitFlags.reindex l r X Z a b fs u v w p q t
   o equiv_path _ _ (ap flag_realization peq^).
Definition drawing:=RawPolarDrawing.RawPolarDrawing.drawing l r X Z a b fs bd see center rs o origin.
Context (post:Join S (Coeq l r)->space N A D)(at_pole:forall s,center s=post(joinl s)).
Definition equator:=forall x,see(rim x)=post(joinr x).
Definition meridians (h:equator):=forall s x,
 (ap see (included s x)^ @ rs s (part s x)) @ at_pole s = h x @ ap post (jglue s x)^.
Let sorted:IsTrunc 1 (FlagCells.flag_graph K):=transport (fun k=>IsTrunc 1 (FlagCells.flag_graph k)) peq^ one.
Context (h:equator)(m:meridians h).
Let adjusted (s:S)(x:G.unsorted_cap l r X Z a b s):=rs s x @ at_pole s.
Let join_rim s x:=concat_p_pp _ _ _ @ m s x.
Definition compares:drawing==post o SignedExplicitDisks.SignedExplicitDisks.chart L hv lab edge face:=
 fun x=>RawChartFromRim.RawChartFromRim.with_centers l r X Z a b sorted post see adjusted h join_rim
   fs bd center rs at_pole (fun _ _=>1) (origin x).
Local Notation index:=(CapExplicitFlags.CapExplicitFlags.reindex l r X Z a b fs u v w p q t).
Definition on_sorted (x:flag_realization K):=
 RawChartFromRim.RawChartFromRim.with_centers l r X Z a b sorted post see adjusted h join_rim
   fs bd center rs at_pole (fun _ _=>1) (index x).
Definition on_sorted_node (x:C.zero lab):on_sorted(C.flag_point K (inl x))=h(coeq x).
Proof.
 refine ((concat_p1 _)^ @ _).
 exact (RawChartFromRim.RawChartFromRim.graph_on_rim l r X Z a b sorted post see adjusted h join_rim (coeq x)).
Defined.
End Chart.
End SortedChartCriterion.
