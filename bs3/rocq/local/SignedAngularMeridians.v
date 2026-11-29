From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedPhysicalRadii SortedAngularMeridians.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SignedAngularMeridians.
Local Notation labels:=ThreeRaySegments.ThreeRaySegments.labels.
Local Notation near:=ThreeRaySegments.ThreeRaySegments.adjacent.
Local Notation allowed:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Local Notation wire:=OuterConeContraction.OuterConeContraction.wire.
Local Notation draw:=EquatorialMeridianCone.EquatorialMeridianCone.draw.
Local Notation coded:=ThreeRayRim.ThreeRayRim.label.
Local Notation radial:=SortedPhysicalRadii.SortedPhysicalRadii.radial.
Local Notation sorted:=SortedGraphRadii.SortedGraphRadii.radial.
Section axial.
Context `{Univalence}{I A D U:Type}(L:I->Type){hA:IsHSet A}{hD:IsHSet D}(g:U<~>D)
 (one:IsTrunc 1 (Join A D)).
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(graph:IsTrunc 1 (FlagCells.flag_graph P))
 (lab:flag_vertex P->cap_label A)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap(lab(flag_src P(flag_first P t)))(lab(flag_tgt P(flag_first P t)))(lab(flag_tgt P(flag_last P t))))
 (color:flag_vertex P->labels Bool A D)(adj:forall e,near(color(flag_src P e))(color(flag_tgt P e)))
 (ok:forall s z,allowed ((@inl A D) s) (color(ColoredCaps.ColoredCaps.erase lab s z))).
Local Notation l:=(ColoredCaps.ColoredCaps.vl P lab).
Local Notation r:=(ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation V:=(ColoredCaps.ColoredCaps.zero lab).
Local Notation K:=(ColoredCaps.ColoredCaps.sorted P lab edge face).
Let group:IsTrunc 1 (FlagCells.flag_graph K):=transport (fun k=>IsTrunc 1(FlagCells.flag_graph k))
 (ColoredCaps.ColoredCaps.sorted_eq P hv lab edge face)^ graph.
Context (code:V->Bool+U)(arr:forall e,wire(code(l e))(code(r e)))
 (tags:forall z:V,color z.1=coded (fun u:U=>inr(g u):A+D) (code z))(read:Coeq l r->Join Bool U)(agrees:read==draw l r code arr).
Local Ltac from_radii use_group term:=
 let rs:=eval cbv beta iota zeta delta [radial] in (radial L lab edge face color adj (@inl A D) ok) in
 lazymatch rs with ?h ?lv ?rv ?X ?Z ?a ?b ?t ?d ?f ?n ?e ?p ?k=>
 lazymatch use_group with true=>exact (term g one lv rv X Z a b group t d f n e k code arr tags read agrees) |
 false=>exact (term g one lv rv X Z a b t d f n e k code arr tags read agrees) end end.
Definition axial_h:=ltac:(from_radii constr:(false) uconstr:(SortedAngularMeridians.SortedAngularMeridians.axial_h)).
Definition axial_m:=ltac:(from_radii constr:(true) uconstr:(SortedAngularMeridians.SortedAngularMeridians.axial_m)).
Definition axial_node:=ltac:(from_radii constr:(false) uconstr:(SortedAngularMeridians.SortedAngularMeridians.axial_node)).
End axial.
Section diagonal.
Context `{Univalence}{I A D:Type}(L:I->Type){hA:IsHSet A}{hD:IsHSet D}
 (one:IsTrunc 1 (Join A D)).
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(graph:IsTrunc 1 (FlagCells.flag_graph P))
 (lab:flag_vertex P->cap_label D)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap(lab(flag_src P(flag_first P t)))(lab(flag_tgt P(flag_first P t)))(lab(flag_tgt P(flag_last P t))))
 (color:flag_vertex P->labels Bool A D)(adj:forall e,near(color(flag_src P e))(color(flag_tgt P e)))
 (ok:forall s z,allowed ((@inr A D) s) (color(ColoredCaps.ColoredCaps.erase lab s z))).
Local Notation l:=(ColoredCaps.ColoredCaps.vl P lab).
Local Notation r:=(ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation V:=(ColoredCaps.ColoredCaps.zero lab).
Local Notation K:=(ColoredCaps.ColoredCaps.sorted P lab edge face).
Let group:IsTrunc 1 (FlagCells.flag_graph K):=transport (fun k=>IsTrunc 1(FlagCells.flag_graph k))
 (ColoredCaps.ColoredCaps.sorted_eq P hv lab edge face)^ graph.
Context (code:V->Bool+A)(arr:forall e,wire(code(l e))(code(r e)))
 (tags:forall z:V,color z.1=coded (@inl A D) (code z))(read:Coeq l r->Join Bool A)(agrees:read==draw l r code arr).
Local Ltac from_radii use_group term:=
 let rs:=eval cbv beta iota zeta delta [radial] in (radial L lab edge face color adj (@inr A D) ok) in
 lazymatch rs with ?h ?lv ?rv ?X ?Z ?a ?b ?t ?d ?f ?n ?e ?p ?k=>
 lazymatch use_group with true=>exact (term one lv rv X Z a b group t d f n e k code arr tags read agrees) |
 false=>exact (term one lv rv X Z a b t d f n e k code arr tags read agrees) end end.
Definition diagonal_h:=ltac:(from_radii constr:(false) uconstr:(SortedAngularMeridians.SortedAngularMeridians.diagonal_h)).
Definition diagonal_m:=ltac:(from_radii constr:(true) uconstr:(SortedAngularMeridians.SortedAngularMeridians.diagonal_m)).
Definition diagonal_node:=ltac:(from_radii constr:(false) uconstr:(SortedAngularMeridians.SortedAngularMeridians.diagonal_node)).
End diagonal.
End SignedAngularMeridians.
