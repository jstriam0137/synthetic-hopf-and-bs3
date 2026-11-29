From HoTT Require Import Basics Types Colimits.Coeq.
Require Import PolygonSemicircles PolygonWalkWeight.
Local Open Scope path_scope.
Module DirectedDartPaths.
Section Graph.
Context {V E D:Type} (v:D->V) (e:D->E) (out:V + E<~>D)
  (c:forall x,v(out(inl x))=x) (m:forall y,e(out(inr y))=y).
Local Notation step := (polygon_next v e out).
Local Notation chart := (directed_incidence_chart v e out c m).
Local Notation node := (@coeq _ _ (fun d=>@inl V E (v d)) (fun d=>@inr V E (e d))).
Local Notation il := (fun x:V=>@inl V E (v(out(inl x)))).
Local Notation ir := (fun x:V=>@inr V E (e(out(inl x)))).
Local Notation jl := (fun y:E=>@inl V E (v(out(inr y)))).
Local Notation jr := (fun y:E=>@inr V E (e(out(inr y)))).
Local Notation l := (PolygonSemicircles.L il jl).
Local Notation r := (PolygonSemicircles.R ir jr).
Local Notation l' := (PolygonSemicircles.L' il jr).
Local Notation r' := (PolygonSemicircles.R' ir jl).
Local Definition to_source (z:V + E) : z=l' z :=
  match z with inl x=>(ap inl (c x))^ | inr y=>(ap inr (m y))^ end.
Local Definition to_target (z:V + E) : step z=r' z :=
  match z with inl _=>1 | inr _=>1 end.
Local Definition raw_left (z:V + E) : l z=inl(v(out z)) :=
  match z with inl _=>1 | inr _=>1 end.
Local Definition raw_right (z:V + E) : r z=inr(e(out z)) :=
  match z with inl _=>1 | inr _=>1 end.
Local Definition number := functor_coeq (f:=idmap) (g:=step) (f':=l') (g':=r') idmap idmap to_source to_target.
Local Definition undo := (polygon_reverse_edges il ir jl jr)^-1.
Local Definition labels := functor_coeq (f:=l) (g:=r) (f':=fun d=>inl(v d)) (g':=fun d=>inr(e d)) out idmap raw_left raw_right.
Local Definition on_edge (x:V + E) : ap chart (cglue x)=
  ap node (to_source x) @
    match x as z return node (l' z)=node (r' z) with
    | inl t=>cglue (out (inl t))
    | inr u=>(cglue (out (inr u)))^
    end @ ap node (to_target x)^.
Proof.
  change (ap chart (cglue x)) with (ap (labels o undo o number) (cglue x)).
  rewrite (ap_compose number (labels o undo)), (functor_coeq_beta_cglue idmap idmap to_source to_target x), !ap_pp.
  rewrite <- (ap_compose coeq (labels o undo)).
  rewrite (ap_compose undo labels (cglue x)).
  change (ap undo (cglue x)) with (ap (Coeq_rec (Coeq l r) coeq (PolygonSemicircles.bw il ir jl jr)) (cglue x)).
  rewrite (Coeq_rec_beta_cglue (f:=l') (g:=r') (Coeq l r) coeq (PolygonSemicircles.bw il ir jl jr) x).
  destruct x as [t|u].
  - change (PolygonSemicircles.bw il ir jl jr (inl t)) with (@cglue _ _ l r (inl t)).
    unfold labels. rewrite (functor_coeq_beta_cglue out idmap raw_left raw_right (inl t)).
    cbn [raw_left raw_right to_target]. hott_simpl.
  - change (PolygonSemicircles.bw il ir jl jr (inr u)) with (@cglue _ _ l r (inr u))^.
    rewrite ap_V. unfold labels. rewrite (functor_coeq_beta_cglue out idmap raw_left raw_right (inr u)).
    cbn [raw_left raw_right to_target]. hott_simpl.
Defined.
Definition at_corner (x:V) : ap chart (cglue (inl x))=
  ap node (ap inl (c x))^ @ cglue(out (inl x)) :=
  on_edge (inl x) @ concat_p1 _.
Definition at_side (y:E) : ap chart (cglue (inr y))=
  ap node (ap inr (m y))^ @ (cglue(out (inr y)))^ :=
  on_edge (inr y) @ concat_p1 _.
End Graph.
End DirectedDartPaths.
