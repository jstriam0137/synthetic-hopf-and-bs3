From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
Require Import FlagCells SignedFlags Hemisphere EquatorPolygon.
Require CapEquatorEdges AngularSector CapPolygonSectors SharedAngularCode.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapSectorCode.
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
Context {N D Tags:Type}(l r:D->N)(e:D<~>filtered_edge lab)(v:N<~>equator_nodes lab)
  (p:forall z,v(l z)=fs(e z))(q:forall z,v(r z)=ft(e z)).
Local Notation poly := (functor_coeq e v p q).
Context (read:equator_graph lab->Join Bool Tags).
Local Notation code := SharedAngularCode.SharedAngularCode.code.
Local Notation valid := SharedAngularCode.SharedAngularCode.valid.
Context (c:code l r (read o flt^-1 o poly)).
Local Definition middle := SharedAngularCode.SharedAngularCode.forward l r fs ft e v p q
 (read o flt^-1 o poly) (read o flt^-1) (fun _=>1) c.
Local Definition close x : read (flt^-1 (CapEquatorEdges.CapEquatorEdges.direct lab edge x))=read(raw x) :=
 ap read (ap flt^-1 (CapEquatorEdges.CapEquatorEdges.direct_agrees hv lab edge x)^ @ eissect flt (raw x)).
Definition labels := SharedAngularCode.SharedAngularCode.backward vl vr fs ft darts equiv_idmap left_point right_point
  (read o raw) (read o flt^-1) close middle.
Context (north:Bool)(half:sector l r (read o flt^-1 o poly) (joinl north))
  (ok:valid l r (read o flt^-1 o poly) c north half).
Definition covers : valid vl vr (read o raw) labels north
 (CapPolygonSectors.CapPolygonSectors.from_polygon hv lab edge l r e v p q read (joinl north) half).
Proof.
 unfold labels,middle,CapPolygonSectors.CapPolygonSectors.from_polygon.
 apply SharedAngularCode.SharedAngularCode.backward_valid.
 apply SharedAngularCode.SharedAngularCode.forward_valid. exact ok.
Defined.
End Cap.
End CapSectorCode.
