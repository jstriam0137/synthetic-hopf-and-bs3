From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells Hemisphere.
Require CapGluing ColoredCaps CapCellChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapExplicitFlags.
Section Split.
Context {S V E:Type} (l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s)
 (F:S->Type)(u v w:forall s,F s->E+D s)
 (p:forall s t,CapGluing.CapGluing.start l (a s) (u s t)=CapGluing.CapGluing.start l (a s) (w s t))
 (q:forall s t,CapGluing.CapGluing.finish r (b s) (u s t)=CapGluing.CapGluing.start l (a s) (v s t))
 (h:forall s t,CapGluing.CapGluing.finish r (b s) (v s t)=CapGluing.CapGluing.finish r (b s) (w s t)).
Local Notation K := (CapGluing.CapGluing.total_presentation l r X D a b F u v w p q h).
Local Notation Kc := (CapGluing.CapGluing.cap_presentation l r X D a b F u v w p q h).
Local Notation bd := (CapGluing.CapGluing.cap_boundary l r X D a b F u v w p q h).
Definition reindex : flag_realization K <~> CapGluing.CapGluing.raw_total l r X D a b F bd.
Proof.
  snapply (equiv_pushout (CapGluing.CapGluing.disks_and_circles F) equiv_idmap equiv_idmap).
  - intros [[s t] z]. exact (CapGluing.CapGluing.boundary_image l r X D a b F u v w p q h s t z).
  - intros [[s t] z]. reflexivity.
Defined.
Definition chart (disks:forall s,Contr (flag_realization (Kc s))) : flag_realization K <~> Join S (Coeq l r) :=
  @Build_Equiv _ _ (CapCellChart.CapCellChart.attach_chart l r X D a b F bd)
    (CapCellChart.CapCellChart.attach_chart_equiv l r X D a b F bd disks) oE reindex.
End Split.
Section Colored.
Context `{Univalence} {S:Type} `{IsHSet S} (P:FlagPresentation)
 (hv:IsHSet (flag_vertex P)) (lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e)))
 (face:forall t,meets_cap (lab (flag_src P (flag_first P t))) (lab (flag_tgt P (flag_first P t)))
   (lab (flag_tgt P (flag_last P t)))).
Local Notation l := (ColoredCaps.ColoredCaps.vl P lab).
Local Notation r := (ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation a := (ColoredCaps.ColoredCaps.al P lab).
Local Notation b := (ColoredCaps.ColoredCaps.ar P lab edge).
Local Notation Kc := (ColoredCaps.ColoredCaps.sorted_cap P lab edge face).
Local Notation peq := (ColoredCaps.ColoredCaps.sorted_eq P hv lab edge face).
Local Notation disk := ColoredCaps.ColoredCaps.disk.
Definition colored (disks:forall s,Contr (flag_realization (Kc s))) :
 flag_realization P <~> Join S (ColoredCaps.ColoredCaps.equator P lab edge).
Proof.
  refine (_ oE equiv_path _ _ (ap flag_realization peq^)).
  exact (chart l r (disk lab) (disk (ColoredCaps.ColoredCaps.elab P lab)) a b _ _ _ _ _ _ _ disks).
Defined.
End Colored.
End CapExplicitFlags.
