From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedCornerPaths SortedFlagGraph.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SortedFaceCorner.
Module G:=CapGluing.CapGluing.
Module C:=ColoredCaps.ColoredCaps.


Section Flag.
Context `{Univalence}{I S:Type}(L:I->Type){hS:IsHSet S}.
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
Context (hv:IsHSet(flag_vertex P)).
Local Notation peq:=(C.sorted_eq P hv lab edge face).
Local Notation forget:=(SortedFlagGraph.SortedFlagGraph.forget L lab edge face).
Local Notation nodes:=(SortedFlagGraph.SortedFlagGraph.agrees L hv lab edge face).
Local Notation index:=(CapIncidenceLabels.CapIncidenceLabels.sorted_triangle L hv lab edge face).
Local Notation co:=(@coeq _ _ (flag_src P) (flag_tgt P)).
Local Notation base:=Circle.base.
Local Notation start:=SortedCornerPaths.SortedCornerPaths.first_of.
Definition forget_vertices {x y:flag_vertex K}(p:x=y):
 ap forget (ap coeq p)=ap co (ap vread p).
Proof. destruct p. reflexivity. Defined.
Definition starts (s:S)(k:fs s)(n:vread(G.number_seed X s (G.start l (a s) (u s k)))=start P k.1):
 ap co n=
 (nodes (FlagCells.boundary_loop K ((s;k),base)) @ ap forget (G.boundary_image l r X Z a b fs u v w p q h s k base))^ @
 (FlagDrawingRelabel.FlagDrawingRelabel.boundary peq (s;k) base @ ap (fun t=>FlagCells.boundary_loop P (t,base)) (index (s;k))).
Proof.
 pose (from_node:=FlagGraphRelabel.FlagGraphRelabel.at_point peq (start K (s;k))).
 pose (vs:=(C.sorted_vertices P hv lab edge face).2 (start K (s;k))).
 pose (step:=G.begin_comm l X Z a s (u s k)).
 pose (left:=SortedCornerPaths.SortedCornerPaths.first_label peq (s;k)).
 refine (SortedCornerPaths.SortedCornerPaths.paste hv co from_node vs (ap vread step) left
  (ap (start P) (index (s;k))) n @ _).
 apply concat2.
 - apply ap. exact ((SortedFlagGraph.SortedFlagGraph.at_vertex L hv lab edge face (start K (s;k)))^ @@
    (forget_vertices step)^).
 - exact ((SortedCornerPaths.SortedCornerPaths.boundary_base peq (s;k))^ @@
    (SortedCornerPaths.SortedCornerPaths.first_image P (index (s;k)))^).
Defined.
End Flag.
End SortedFaceCorner.
