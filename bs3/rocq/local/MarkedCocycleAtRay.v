From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Module MarkedCocycleAtRay.
Section Charts.
Context {X Y C D:Type}(f:X->Y)(r:X->X)(anti:Y->Y)(comm:f o r==anti o f)
 (a:C->C)(b:D->D)(e:C->D)(cross:forall z,b(e z)=e(a z))(ray:D->Y).
Context (ray_action:forall z,anti(ray z)=ray(b z)).
Definition ray_step (z:C):anti(ray (e z))=ray(e (a z)):=ray_action(e z) @ ap ray (cross z).
Context (x y:X)(move:r x=y)(n s v:C)(q:a n=s)(hn:n=v)
 (pn:f x=ray(e n))(ps:f y=ray(e s)).
Let hs:=q^ @ ap a hn.
Let source_step:=ray_step n @ ap ray (ap e q).
Definition reindex_step:
 source_step @ ap ray (ap e hs) = ap anti (ap ray (ap e hn)) @ ray_step v.
Proof.
 destruct hn,q. unfold source_step,hs. cbn [ap inverse concat]. hott_simpl.
Defined.
Context (computed:ap f move @ ps=comm x @ ap anti pn @ source_step).
Local Opaque source_step hs ray_step.
Definition at_mark:ap f move @ (ps @ ap ray (ap e hs)) =
 comm x @ ap anti (pn @ ap ray (ap e hn)) @ ray_step v.
Proof.
 rewrite concat_p_pp, computed, ap_pp. rewrite !concat_pp_p.
 rewrite reindex_step. reflexivity.
Defined.
End Charts.
Section Signs.
Context {C J:Type}(a:C->C){j k:J->C}(bridge:j==k){pos neg:J}
 {z:C}(q:a(k pos)=z)(finite:z=k neg).
Let south0:=q @ finite.
Let south:=(ap a (bridge pos) @ south0) @ (bridge neg)^.
Definition south_gauge: (q^ @ ap a (bridge pos)^) @ south = finite @ (bridge neg)^.
Proof. unfold south,south0. rewrite ap_V, !concat_pp_p, !concat_V_pp. reflexivity. Defined.
End Signs.
End MarkedCocycleAtRay.
