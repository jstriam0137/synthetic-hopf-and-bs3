From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Module PolygonCocycleAtNode.
Section JoinMaps.
Context {V C D:Type}(s:V->V)(a:C->C)(e:C->D)(b:D->D)(cross:forall z,b (e z)=e (a z)).
Let F:=functor_join s a.
Let G:=functor_join s b.
Let g:=functor_join (idmap:V->V) e.
Definition natural (u:Join V C):g (F u)=G(g u):=
 (functor_join_compose s a idmap e u)^ @
 functor2_join (fun _=>1) (fun y=>(cross y)^) u @
 functor_join_compose (idmap:V->V) e s b u.
Definition at_equator (c:C):natural(joinr c)=ap joinr (cross c)^.
Proof. unfold natural. cbn. hott_simpl. Defined.
Definition diagram {u v w:Join V C}{c c':C}(m:v=w)(q:v=F u)(p:u=joinr c)(r:w=joinr c')(edge:a c=c')
 (square:m@r=q @ ap F p @ ap joinr edge):
 ap g m @ ap g r = (ap g q @ natural u) @ ap G (ap g p) @ ap joinr (cross c @ ap e edge).
Proof.
 revert q square. revert u p. refine (paths_ind_r _ _ _). intros q square. cbn [ap] in *. rewrite concat_p1 in square.
 rewrite concat_p1, (at_equator c), <- ap_pp, square, ap_pp.
 rewrite (ap_compose joinr g edge)^. change (g o joinr) with (@joinr V D o e).
 rewrite (ap_compose e joinr edge), (ap_pp joinr (cross c) (ap e edge)), ap_V.
 hott_simpl. rewrite ap_V, concat_pV_p. reflexivity.
Defined.
End JoinMaps.
End PolygonCocycleAtNode.
