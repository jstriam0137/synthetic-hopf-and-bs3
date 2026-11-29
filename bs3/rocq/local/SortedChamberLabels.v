From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags Hemisphere FlagCells AxisCharts DiagonalCharts.
Require CapFlagCarriers ThreeRayPolarRadius ColoredCaps.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedChamberLabels.
Local Notation zero:=ColoredCaps.ColoredCaps.zero.
Local Notation disk:=ColoredCaps.ColoredCaps.disk.
Local Notation erase:=ColoredCaps.ColoredCaps.erase.
Local Notation permitted:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Local Notation fits:=ColoredCaps.ColoredCaps.fits.
Local Definition priority {A D:Type}(x:cap_label A)(y:cap_label D)(b:Bool):Bool+(A+D):=
 match x with inl a=>inr(inl a)|inr _=>match y with inl d=>inr(inr d)|inr _=>inl b end end.
Local Definition allowed_ax {A D:Type}(s:A)(x:cap_label A)(y:cap_label D)(b:Bool):
 fits (inl s) x->permitted (inl s) (priority x y b).
Proof. destruct x as [a|[]],y as [d|[]];cbn;try exact (fun p=>(path_sum_inl _ p)^);exact (fun _=>tt). Defined.
Local Definition allowed_di {A D:Type}(s:D)(x:cap_label A)(y:cap_label D)(b:Bool):
 fits (inl s) y->permitted (inr s) (priority x y b).
Proof. destruct x as [a|[]],y as [d|[]];cbn;try exact (fun p=>(path_sum_inl _ p)^);exact (fun _=>tt). Defined.
Local Definition in_region {X S:Type}(lab:X->cap_label S)(s:S)(v:zero lab+disk lab s):
 fits (inl s) (lab(erase lab s v)).
Proof.
 destruct v as [[v p]|[v p]]; change (fits (inl s) (lab v)).
 - exact (transport (fits (inl s)) p^ tt).
 - exact (transport (fits (inl s)) p^ 1).
Defined.
Section Labels.
Context `{Funext}{I P:Type}`{Finite I,Finite P}(i:I)(inh:merely I)
  (other:forall j,merely(other_axis I j))(L:I->Type)(side:forall j,L j->P).
Local Notation K:=(signed_axis_presentation I L).
Local Notation ax:=(axis_color L i).
Local Notation di:=(diagonal_color inh other L side).
Context (normal:flag_vertex K->Bool).
Local Notation color:=(CapFlagCarriers.CapFlagCarriers.axial_first i inh other L side normal).
Definition axial (s:L i)(v:zero ax+disk ax s):permitted (inl s) (color(erase ax s v)).
Proof. exact (allowed_ax s (ax(erase ax s v)) (di(erase ax s v)) (normal(erase ax s v)) (in_region ax s v)). Defined.
Definition diagonal (s:P)(v:zero di+disk di s):permitted (inr s) (color(erase di s v)).
Proof. exact (allowed_di s (ax(erase di s v)) (di(erase di s v)) (normal(erase di s v)) (in_region di s v)). Defined.
End Labels.
Section Centers.
Context `{Univalence}{I P:Type}`{Finite I,Finite P}(i:I)(inh:merely I)
  (other:forall j,merely(other_axis I j))(L:I->Type)(side:forall j,L j->P).
Local Notation K:=(signed_axis_presentation I L).
Local Notation ax:=(axis_color L i).
Local Notation di:=(diagonal_color inh other L side).
Local Notation flab:=ColoredCaps.ColoredCaps.flab.
Local Notation choice:=ColoredCaps.ColoredCaps.choice.
Definition axial_center ed face (t:flag_triangle K):
 flab K ax ed face t=CapFlagCarriers.CapFlagCarriers.which_i i L t:=
 path_sum_inl _ (snd (snd (choice K ax ed face t).2)).
Definition diagonal_center ed face (t:flag_triangle K):
 flab K di ed face t=CapFlagCarriers.CapFlagCarriers.which_d L side t:=
 path_sum_inl _ (fst (choice K di ed face t).2).
End Centers.
End SortedChamberLabels.
