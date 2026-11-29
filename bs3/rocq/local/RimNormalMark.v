From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require ThreeRayRim.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module RimNormalMark.
(** The equatorial graph homotopy first undoes the angular reading path.
    At a marked vertex that path is also the first leg of the chart ray. *)
Definition cancel_reading {Z Y:Type}(include actual:Z->Y)(rim:include==actual)
 {u v w:Z}{point:Y}(tag:point=include v)(reading:u=v)(normal:v=w)
 (fixed:include w=actual w)(at_normal:rim w=fixed):
 ((tag @ (ap include reading)^) @ rim u) @ ap actual (reading @ normal)
   = (tag @ ap include normal) @ fixed.
Proof.
 destruct reading,normal. cbn [ap inverse concat]. rewrite at_normal.
 rewrite !concat_p1. reflexivity.
Defined.

(** Apply the located-vertex path once on the chart and once on the
    drawing. Naturality identifies the resulting marked paths. *)
Definition relocate {X Z C Y:Type}(raw:X->Z)(cell:Z->C)(out:C->Y)
 (drawing:X->Y)(H:drawing==out o cell o raw){x0 x:X}(located:x0=x)
 {q:Z}(at_vertex:raw x0=q){target:C}(angle:cell q=target)
 (mark:drawing x=out target)(edge:drawing x0=out(cell q))
 (at_graph:H x0 @ ap (out o cell) at_vertex=edge)
 (at_rim:edge @ ap out angle=ap drawing located @ mark):
 H x @ ap out (ap cell (ap raw located^ @ at_vertex) @ angle)=mark.
Proof.
 destruct located,at_vertex,angle.
 cbn [ap inverse concat] in *.
 rewrite !concat_p1 in *. rewrite <-at_graph in at_rim. exact (at_rim @ concat_1p _).
Defined.

Section Labels.
Local Notation see:=IncidenceFans.IncidenceFans.ray.
Local Notation ray:=ThreeRaySegments.ThreeRaySegments.ray.
Local Notation labels:=ThreeRaySegments.ThreeRaySegments.labels.
Local Notation embed:=ThreeRayRim.ThreeRayRim.include.
Local Notation label:=ThreeRayRim.ThreeRayRim.label.
Local Notation node:=ThreeRayRim.ThreeRayRim.node.
Context {V A D:Type}(s:V->A+D).
Local Definition carry (x y:Bool+V)(p:x=y):
 node s x @ ap (embed s) (ap see p) =
 ap ray (ap (label s) p) @ node s y.
Proof. destruct p. exact (concat_p1 _ @ (concat_1p _)^). Defined.
Definition labeled_normal {B:labels Bool A D}(b:Bool)(x:Bool+V)
 (tag:B=label s x)(normal:x=inl b)(total:B=inl b)
 (set:IsHSet (labels Bool A D)):
 (ap ray tag @ node s x) @ ap (embed s) (ap see normal)=ap ray total.
Proof.
 rewrite concat_pp_p,carry,concat_p1.
 refine ((ap_pp ray tag (ap (label s) normal))^ @ _).
 apply ap. apply (@path_ishprop _ (@istrunc_paths _ _ set _ _)).
Defined.
End Labels.
End RimNormalMark.
