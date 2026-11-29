From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq.
Require Import FlagCells SignedFlags Hemisphere.
Require CapIncidenceLabels FlagGraphRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedFlagGraph.
Module C:=ColoredCaps.ColoredCaps.
Module G:=CapGluing.CapGluing.
Section Flag.
Context `{Univalence}{I S:Type}(L:I->Type){hS:IsHSet S}.
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t)))
                         (lab(flag_tgt P(flag_last P t)))).
Local Notation elab:=(C.elab P lab).
Local Notation K:=(C.sorted P lab edge face).
Local Notation peq:=(C.sorted_eq P hv lab edge face).
Local Notation v:=(C.all_labels lab).
Local Notation e:=(C.all_labels elab).
Definition source (k:flag_edge K):v(flag_src K k)=flag_src P (e k).
Proof.
 destruct k as [k|[s k]];[reflexivity|].
 exact (C.erased_all lab s _ @ C.cl P lab s (inr k)).
Defined.
Definition target (k:flag_edge K):v(flag_tgt K k)=flag_tgt P (e k).
Proof.
 destruct k as [k|[s k]];[reflexivity|].
 exact (C.erased_all lab s _ @ C.cr P lab edge s (inr k)).
Defined.
Definition forget:=functor_coeq e v source target.
Definition agrees:FlagGraphRelabel.FlagGraphRelabel.relabel peq==forget:=
 FlagGraphRelabel.FlagGraphRelabel.compares peq hv v e (C.sorted_vertices P hv lab edge face).2
    (CapIncidenceLabels.CapIncidenceLabels.sorted_edge L hv lab edge face) source target.
Definition at_vertex (x:flag_vertex K):= 
 FlagGraphRelabel.FlagGraphRelabel.at_vertex peq hv v e (C.sorted_vertices P hv lab edge face).2
    (CapIncidenceLabels.CapIncidenceLabels.sorted_edge L hv lab edge face) source target x.
End Flag.
End SortedFlagGraph.
