From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require ChartReadingAtVertex MarkedCocycleAtRay.
Local Open Scope path_scope.
Module SignedVertexMarks.
Module C:=MarkedCocycleAtRay.MarkedCocycleAtRay.
Module R:=ChartReadingAtVertex.ChartReadingAtVertex.
Section Marking.
Context {X V D E:Type}(r:X->X)(s:V->V)(a:D->D)(b:E->E)(e:D->E)(step:forall z,b(e z)=e(a z))
 (cap:X->Join V D).
Let g:=functor_join (idmap:V->V) e.
Let op:=functor_join s b.
Let f:=g o cap.
Context (c:f o r==op o f)(x y:X)(move:r x=y)(n k v:D)(q:a n=k)(hn:n=v)
 (pn:cap x=joinr n)(ps:cap y=joinr k)
 (square:ap f move @ ap g ps=c x @ ap op (ap g pn) @ ap joinr (step n @ ap e q)).
Let hs:=q^ @ ap a hn.
Definition at_mark:ap f move @ ap g (ps @ ap joinr hs) =
 c x @ ap op (ap g (pn @ ap joinr hn)) @ ap joinr (step v).
Proof.
 rewrite (R.on_angle idmap e ps hs), (R.on_angle idmap e pn hn).
 refine (@C.at_mark X (Join V E) D E f r op c a b e step joinr (fun z=>idpath(joinr(b z)))
  x y move n k v q hn (ap g pn) (ap g ps) _ @ _).
 - refine (square @ _). apply (ap (concat (c x @ ap op (ap g pn)))). unfold C.ray_step.
   rewrite concat_1p. exact (ap_pp (@joinr V E) (step n) (ap e q)).
 - unfold C.ray_step. rewrite concat_1p. reflexivity.
Defined.
End Marking.
End SignedVertexMarks.
