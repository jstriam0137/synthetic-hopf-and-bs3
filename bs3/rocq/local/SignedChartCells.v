From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Finite.Finite.
Require Import SignedFlags Hemisphere FlagCells.
Require CapGluing ColoredCaps CapExplicitFlags CapChartComparison FiniteGraphPaths.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SignedChartCells.
Section Finite.
Context `{Univalence} {I:Set} `{Finite I} (L:I->Set) (f:forall i,Finite (L i)).
Local Existing Instance f.
Local Instance others (i:I):Finite (other_axis I i) := finite_sigma (fun j=>j<>i).
Local Notation P := (signed_axis_presentation I L).
Local Definition vertices : Finite (flag_vertex P).
Proof. cbn [flag_vertex signed_axis_presentation]. unfold SignedFlags.rv, SignedFlags.Vertex, SignedFlags.Edge, SignedFlags.Face. exact _. Defined.
Local Definition edges : Finite (flag_edge P).
Proof. cbn [flag_edge signed_axis_presentation]. unfold SignedFlags.re, SignedFlags.incidence01, SignedFlags.incidence12, SignedFlags.incidence02, SignedFlags.Edge, SignedFlags.Face. exact _. Defined.
Definition rank_graph_groupoid (conn:IsConnected (Tr 0) (flag_realization P)) : IsTrunc 1 (FlagCells.flag_graph P) :=
 @FiniteGraphPaths.FiniteGraphPaths.connected_graph _ (flag_edge P) (@decidablepaths_finite _ _ edges)
    (flag_vertex P) (flag_src P) (flag_tgt P) vertices (FiniteGraphPaths.FiniteGraphPaths.vertex_paths P conn).
End Finite.

Section Signed.
Context `{Univalence} {S I:Type} `{IsHSet S} (L:I->Type).
Local Notation P := (signed_axis_presentation I L).
Context (one:IsTrunc 1 (FlagCells.flag_graph P)) (hv:IsHSet (flag_vertex P))
 (lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e)))
 (face:forall t,meets_cap (lab (flag_src P (flag_first P t))) (lab (flag_tgt P (flag_first P t)))
   (lab (flag_tgt P (flag_last P t)))).
Local Notation l := (ColoredCaps.ColoredCaps.vl P lab).
Local Notation r := (ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation X := (ColoredCaps.ColoredCaps.disk lab).
Local Notation D := (ColoredCaps.ColoredCaps.disk (ColoredCaps.ColoredCaps.elab P lab)).
Local Notation a := (ColoredCaps.ColoredCaps.al P lab).
Local Notation b := (ColoredCaps.ColoredCaps.ar P lab edge).
Local Notation Kc := (ColoredCaps.ColoredCaps.sorted_cap P lab edge face).
Local Notation peq := (ColoredCaps.ColoredCaps.sorted_eq P hv lab edge face).
Local Definition filter := CapGluing.CapGluing.filter_graph l r (CapGluing.CapGluing.global_a X D a)
   (CapGluing.CapGluing.global_b X D b).
Local Definition groupoid : IsTrunc 1 (CapGluing.CapGluing.Fwhole l r X D a b) :=
  @istrunc_equiv_istrunc _ _ (filter oE equiv_path _ _ (ap FlagCells.flag_graph peq^)) 1 one.
Definition colored_cells (disks:forall s,Contr (flag_realization (Kc s))) :
 ColoredCaps.ColoredCaps.colored_chart P hv lab edge face disks ==
   CapExplicitFlags.CapExplicitFlags.colored P hv lab edge face disks.
Proof.
  intro z.
  let k:=eval cbv beta iota delta [ColoredCaps.ColoredCaps.sorted_cap] in (Kc) in
  lazymatch k with
  | @CapGluing.CapGluing.cap_presentation _ _ _ _ _ _ _ _ _ ?F ?u ?v ?w ?p ?q ?h =>
     let bd:=constr:(CapGluing.CapGluing.cap_boundary l r X D a b F u v w p q h) in
     let pt:=constr:(CapExplicitFlags.CapExplicitFlags.reindex l r X D a b F u v w p q h
           (equiv_path _ _ (ap flag_realization peq^) z)) in
     exact (CapChartComparison.CapChartComparison.chart_equals_explicit l r X D a b groupoid F bd disks pt)
  end.
Defined.
End Signed.
End SignedChartCells.
