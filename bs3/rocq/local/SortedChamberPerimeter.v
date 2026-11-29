From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
Require Import FlagCells SignedFlags Hemisphere.
Require FlagTrianglePerimeter ChamberEdgeTables SortedFlagGraph.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SortedChamberPerimeter.
Module G:=CapGluing.CapGluing.
Module C:=ColoredCaps.ColoredCaps.
Module T:=FlagTrianglePerimeter.FlagTrianglePerimeter.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Section Flag.
Context `{Funext}{I S:Type}(L:I->Type){hS:IsHSet S}.
Local Notation P := (signed_axis_presentation I L).
Context (lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap(lab(flag_src P(flag_first P t)))(lab(flag_tgt P(flag_first P t)))
  (lab(flag_tgt P(flag_last P t)))).
Local Notation elab := (C.elab P lab).
Local Notation K := (C.sorted P lab edge face).
Local Notation vread := (C.all_labels lab).
Local Notation eread := (C.all_labels elab).
Local Notation l := (C.vl P lab).
Local Notation r := (C.vr P lab edge).
Local Notation X := (C.disk lab).
Local Notation Z := (C.disk elab).
Local Notation a := (C.al P lab).
Local Notation b := (C.ar P lab edge).
Local Notation fs := (C.pole_faces P lab edge face).
Local Notation u := (C.ta P lab edge face).
Local Notation v := (C.tb P lab edge face).
Local Notation w := (C.tc P lab edge face).
Local Notation p := (C.p01 P lab edge face).
Local Notation q := (C.p12 P lab edge face).
Local Notation h := (C.p23 P lab edge face).
Local Notation table := (B.table (flag_src P) (flag_tgt P) T.src T.tgt).
Definition physical (t:flag_triangle P):table:=
 (T.vertex (flag_src P) (flag_tgt P) (flag_first P t) (flag_last P t);
 (T.edge (flag_first P t) (flag_last P t) (flag_long P t);
 (T.source (flag_src P) (flag_tgt P) (flag_first P t) (flag_last P t) (flag_long P t) (flag_01 P t) (flag_12 P t),
 T.target (flag_src P) (flag_tgt P) (flag_first P t) (flag_last P t) (flag_long P t) (flag_23 P t)))).
Section Region.
Context (s:S)(f:fs s).
Local Notation left := (G.start l (a s)).
Local Notation right := (G.finish r (b s)).
Local Notation vv := (vread o G.number_seed X s).
Local Notation ee := (eread o G.number_seed Z s).
Local Notation ev := (T.vertex left right (u s f) (v s f)).
Local Notation ed := (T.edge (u s f) (v s f) (w s f)).
Local Definition sl (e:_):vv(left e)=flag_src P (ee e).
Proof. destruct e as [k|k];[reflexivity|exact (SortedFlagGraph.SortedFlagGraph.source L lab edge face (inr(s;k)))]. Defined.
Local Definition sr (e:_):vv(right e)=flag_tgt P (ee e).
Proof. destruct e as [k|k];[reflexivity|exact (SortedFlagGraph.SortedFlagGraph.target L lab edge face (inr(s;k)))]. Defined.
Definition sorted:table :=
 (vv o ev;(ee o ed;
 ((fun k=>ap vv (T.source left right (u s f) (v s f) (w s f) (p s f) (q s f) k) @ sl (ed k)),
 (fun k=>ap vv (T.target left right (u s f) (v s f) (w s f) (h s f) k) @ sr (ed k))))).
Definition edge_id(k:T.side):sorted.2.1 k=(physical f.1).2.1 k.
Proof.
 destruct k.
 - exact (C.erased_all elab s _ @ C.ea P lab edge face s f).
 - exact (C.erased_all elab s _ @ C.eb P lab edge face s f).
 - exact (C.erased_all elab s _ @ C.ec P lab edge face s f).
Defined.
Definition vertex_id(k:T.corner):sorted.1 k=(physical f.1).1 k.
Proof.
 destruct k.
 - exact (sl _ @ ap (flag_src P) (edge_id T.short)).
 - exact (sr _ @ ap (flag_tgt P) (edge_id T.short)).
 - exact (sr _ @ ap (flag_tgt P) (edge_id T.next)).
Defined.
Definition identified (hv:IsHSet(flag_vertex P)):sorted=physical f.1:=
 B.same_table (flag_src P) (flag_tgt P) T.src T.tgt hv sorted (physical f.1) vertex_id edge_id.
End Region.
End Flag.
End SortedChamberPerimeter.
