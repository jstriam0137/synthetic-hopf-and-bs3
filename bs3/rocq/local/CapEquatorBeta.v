From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import GraphQuotient Coeq Pushout.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells Hemisphere SignedFlags.
Require ColoredCaps CapGluing CapEquator PolarCharts AxisCharts DiagonalCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapEquatorBeta.
Module C := ColoredCaps.ColoredCaps.
Module G := CapGluing.CapGluing.
Section Vertices.
Context `{Univalence} {S:Type} `{IsHSet S} (P:FlagPresentation) (hv:IsHSet (flag_vertex P))
  (lab:flag_vertex P -> cap_label S)
  (edge:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e)))
  (face:forall t,meets_cap (lab (flag_src P (flag_first P t))) (lab (flag_tgt P (flag_first P t)))
                             (lab (flag_tgt P (flag_last P t)))).
Local Notation K := (C.sorted P lab edge face).
Local Notation p := (C.sorted_eq P hv lab edge face).
Context (disks:forall s,Contr (flag_realization (C.sorted_cap P lab edge face s))).
Definition chart_at_equator (z:C.zero lab) :
  C.colored_chart P hv lab edge face disks (C.flag_point P z.1) =
  joinr (@coeq _ _ (C.vl P lab) (C.vr P lab edge) z).
Proof.
  pose (w := inl z : flag_vertex K).
  assert (q:transport flag_vertex p w=z.1) by exact ((C.sorted_vertices P hv lab edge face).2 w).
  pose (u:=ap (equiv_path _ _ (ap flag_realization p^)) (ap (C.flag_point P) q)^ @ C.point_back p w).
  refine (ap (G.split_flag_chart _ _ _ _ _ _ _ _ _ _ _ _ _ disks) u @ _).
  reflexivity.
Defined.
End Vertices.

Local Definition graph_path_at_vertex {A:Type} {R S:A->A->Type} (p:R=S) (x:A) :
  equiv_path _ _ (ap (@GraphQuotient A) p) (gq x) = gq x.
Proof. destruct p. reflexivity. Defined.
Section Graph.
Context `{Univalence} {S I:Type} {L:I->Type} `{IsHSet S}.
Local Notation P := (signed_axis_presentation I L).
Context (hv:IsHSet (flag_vertex P)) (lab:flag_vertex P->cap_label S)
  (edge:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e))).
Definition equator_graph_vertex (u:equator_nodes lab) :
  CapEquator.CapEquator.equator_equiv hv lab edge (coeq u)=gq u.
Proof. apply graph_path_at_vertex. Defined.
Context (face:forall t,meets_cap (lab (flag_src P (flag_first P t))) (lab (flag_tgt P (flag_first P t)))
                             (lab (flag_tgt P (flag_last P t))))
  (disks:forall s,Contr (flag_realization (C.sorted_cap P lab edge face s))).
Definition signed_chart_at_equator (z:equator_nodes lab) :
  (equiv_functor_join equiv_idmap (CapEquator.CapEquator.equator_equiv hv lab edge) oE
   C.colored_chart P hv lab edge face disks) (C.flag_point P z.1) = joinr (gq z).
Proof.
  exact (ap (functor_join idmap (CapEquator.CapEquator.equator_equiv hv lab edge))
    (chart_at_equator P hv lab edge face disks z) @ ap joinr (equator_graph_vertex z)).
Defined.
End Graph.

Definition coordinate_equator_beta `{Univalence} {I:Type} `{IsHSet I,DecidablePaths I}
  (L:I->Type) (i:I) (three:merely (SignedFlags.Axis<~>I)) (two:forall j,merely (L j<~>Bool))
  (z:equator_nodes (AxisCharts.axis_color L i)) :
  PolarCharts.PolarCharts.axis_chart L i three two (C.flag_point _ z.1)=joinr (gq z).
Proof. unfold PolarCharts.PolarCharts.axis_chart, C.full_cap_chart. apply signed_chart_at_equator. Defined.
Definition diagonal_equator_beta `{Univalence} {I S:Type} `{Finite.Finite I,Finite.Finite S}
  (inh:merely I) (others:forall j,merely (other_axis I j)) (L:I->Type) (k:forall j,L j<~>S)
  (three:merely (SignedFlags.Axis<~>I)) (two:merely (Bool<~>S))
  (z:equator_nodes (DiagonalCharts.diagonal_color inh others L (fun j=>k j))) :
  PolarCharts.PolarCharts.diagonal_chart inh others L k three two (C.flag_point _ z.1)=joinr (gq z).
Proof. unfold PolarCharts.PolarCharts.diagonal_chart, C.full_cap_chart. apply signed_chart_at_equator. Defined.
End CapEquatorBeta.
