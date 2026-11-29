From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
Require Import FlagCells SignedFlags Hemisphere EquatorPolygon.
Require CapEquatorEdges AngularSector.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapPolygonSectors.
Local Notation sector := AngularSector.AngularSector.sector.
Section Cap.
Context `{Univalence}{I S:Type}{L:I->Type} `{IsHSet I, IsHSet S} `{forall i,IsHSet(L i)}.
Local Notation P := (signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(lab:flag_vertex P->cap_label S)
  (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e))).
Local Notation vl := (ColoredCaps.ColoredCaps.vl P lab).
Local Notation vr := (ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation fs := (filtered_source lab).
Local Notation ft := (filtered_target lab).
Local Notation raw := (CapEquator.CapEquator.equator_equiv hv lab edge).
Local Notation flt := (filtered_polygon lab).
Local Notation darts := (CapEquatorEdges.CapEquatorEdges.edges lab edge).
Local Notation left_point := (CapEquatorEdges.CapEquatorEdges.at_left lab edge).
Local Notation right_point := (CapEquatorEdges.CapEquatorEdges.at_right lab edge).
Context {N D Y:Type}(l r:D->N)(e:D<~>filtered_edge lab)(v:N<~>equator_nodes lab)
  (p:forall z,v(l z)=fs(e z))(q:forall z,v(r z)=ft(e z)).
Local Notation poly := (functor_coeq e v p q).
Context (read:equator_graph lab->Y)(north:Y).
Definition from_polygon (half:sector l r (read o flt^-1 o poly) north):
  sector vl vr (read o raw) north.
Proof.
 pose (middle:=AngularSector.AngularSector.push l r fs ft e v p q _ (read o flt^-1)
     (fun _=>1) north half).
 refine (AngularSector.AngularSector.pull vl vr fs ft darts equiv_idmap left_point right_point
     (read o raw) (read o flt^-1) _ north middle).
 intro z. apply (ap read).
 exact (ap flt^-1 (CapEquatorEdges.CapEquatorEdges.direct_agrees hv lab edge z)^ @ eissect flt (raw z)).
Defined.
End Cap.
End CapPolygonSectors.
