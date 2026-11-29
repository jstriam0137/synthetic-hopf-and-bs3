From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells Hemisphere.
Require ColoredCaps CapExplicitFlags SignedChartCells.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitSignedCapModel.
Module C:=ColoredCaps.ColoredCaps.
Module E:=CapExplicitFlags.CapExplicitFlags.
Module G:=SignedChartCells.SignedChartCells.
Section Model.
Context `{Univalence}{I S:Type} `{IsHSet S}(L:I->Type).
Let P:=signed_axis_presentation I L.
Context (one:IsTrunc 1 (FlagCells.flag_graph P))(hv:IsHSet(flag_vertex P))(lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P (flag_first P t))) (lab(flag_tgt P (flag_first P t)))
   (lab(flag_tgt P (flag_last P t))))
 (disks:forall s,Contr(flag_realization(C.sorted_cap P lab edge face s))).
Context {Y:Type}(post:Join S (C.equator P lab edge)<~>Y).
Definition replacement:flag_realization P<~>Y:=post oE E.colored P hv lab edge face disks.
Definition agrees:(post oE C.colored_chart P hv lab edge face disks)==replacement:=
 fun x=>ap post (G.colored_cells L one hv lab edge face disks x).
End Model.
Ltac extract original k:=
 let e:=eval cbv beta iota zeta delta [C.full_cap_chart] in original in
 lazymatch e with @equiv_compose' _ _ _ ?post (@C.colored_chart ?u ?S ?hs ?P ?hv ?lab ?edge ?face ?disks)=>
 k post S hs P hv lab edge face disks end.
End ExplicitSignedCapModel.
