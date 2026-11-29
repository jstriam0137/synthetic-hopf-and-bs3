From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout GraphQuotient.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SignedExplicitDisks CapEquatorBeta.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CapComparisonVertex.
Section Flag.
Context `{Univalence}{I S:Type} `{IsHSet S}(L:I->Type).
Local Notation P := (signed_axis_presentation I L).
Context (one:IsTrunc 1 (FlagCells.flag_graph P))(hv:IsHSet(flag_vertex P))
 (lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P (flag_first P t))) (lab(flag_tgt P (flag_first P t)))
                         (lab(flag_tgt P (flag_last P t)))).
Local Notation elab := (ColoredCaps.ColoredCaps.elab P lab).
Local Notation D := (ColoredCaps.ColoredCaps.disk elab).
Local Notation X := (ColoredCaps.ColoredCaps.disk lab).
Local Notation F := (ColoredCaps.ColoredCaps.pole_faces P lab edge face).
Local Notation l := (ColoredCaps.ColoredCaps.vl P lab).
Local Notation r := (ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation a := (ColoredCaps.ColoredCaps.al P lab).
Local Notation b := (ColoredCaps.ColoredCaps.ar P lab edge).
Local Notation u := (ColoredCaps.ColoredCaps.ta P lab edge face).
Local Notation v := (ColoredCaps.ColoredCaps.tb P lab edge face).
Local Notation w := (ColoredCaps.ColoredCaps.tc P lab edge face).
Local Notation p := (ColoredCaps.ColoredCaps.p01 P lab edge face).
Local Notation q := (ColoredCaps.ColoredCaps.p12 P lab edge face).
Local Notation h := (ColoredCaps.ColoredCaps.p23 P lab edge face).
Local Notation bd := (CapGluing.CapGluing.cap_boundary l r X D a b F u v w p q h).
Local Notation K := (ColoredCaps.ColoredCaps.sorted P lab edge face).
Local Notation Kc := (ColoredCaps.ColoredCaps.sorted_cap P lab edge face).
Local Notation peq := (ColoredCaps.ColoredCaps.sorted_eq P hv lab edge face).
Local Notation sort := (CapExplicitFlags.CapExplicitFlags.reindex l r X D a b F u v w p q h).
Local Notation raw := (CapCellChart.CapCellChart.attach_chart l r X D a b F bd).
Local Notation chart := (SignedExplicitDisks.SignedExplicitDisks.chart L hv lab edge face).
Definition at_vertex (z:flag_vertex K) (v:flag_vertex P)
 (q:transport flag_vertex peq z=v):
 chart (ColoredCaps.ColoredCaps.flag_point P v)=raw(sort(ColoredCaps.ColoredCaps.flag_point K z)) :=
 ap (raw o sort) (ap (equiv_path _ _ (ap flag_realization peq^)) (ap (ColoredCaps.ColoredCaps.flag_point P) q)^ @
   ColoredCaps.ColoredCaps.point_back peq z).
Definition on_equator (v:ColoredCaps.ColoredCaps.zero lab):
 chart (ColoredCaps.ColoredCaps.flag_point P v.1)=joinr(coeq v) :=
 at_vertex (inl v) v.1 ((ColoredCaps.ColoredCaps.sorted_vertices P hv lab edge face).2 (inl v)).
Definition on_pole (s:S)(v:ColoredCaps.ColoredCaps.disk lab s):
 chart (ColoredCaps.ColoredCaps.flag_point P v.1)=joinl s :=
 at_vertex (inr (s;v)) v.1 ((ColoredCaps.ColoredCaps.sorted_vertices P hv lab edge face).2 (inr (s;v))).
Definition on_polygon (v:equator_nodes lab):
 functor_join (idmap:S->S) (CapEquator.CapEquator.equator_equiv hv lab edge)
  (chart(ColoredCaps.ColoredCaps.flag_point P v.1))=joinr(gq v) :=
 ap (functor_join (idmap:S->S) (CapEquator.CapEquator.equator_equiv hv lab edge)) (on_equator v)
 @ ap joinr (CapEquatorBeta.CapEquatorBeta.equator_graph_vertex hv lab edge v).
End Flag.
End CapComparisonVertex.
