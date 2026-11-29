From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Join.
Require CapCellChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module RegionalPolarChart.
Module G:=CapGluing.CapGluing.
Local Notation cone:=CapCellChart.CapCellChart.cone.
Section Equator.
Context {S Q Y:Type}(B:S->Type)(i:forall s,Q->B s)(post:Join S Q->Y)
 (f:G.glued B i->Y)(angular:forall q,f(G.equator B i q)=post(joinr q))
 (radius:forall s t,f(G.region B i s t)=post(joinl s))
 (meridian:forall s q,ap f (G.from_region B i s q) @ radius s (i s q)=
      angular q @ ap post (jglue s q)^).
Definition compare:f==post o cone B i.
Proof.
 snapply Pushout_ind;[exact angular|exact (fun z=>radius z.1 z.2)|].
 intros [s q]. refine (@transport_paths_FlFr _ _ f (post o cone B i) _ _ _ _ @ _).
 apply moveR_Vp_p_inv. refine (meridian s q @ _).
 apply whiskerL. refine (ap (ap post) (CapCellChart.CapCellChart.cone_glue B i s q)^ @ _).
 exact (ap_compose (cone B i) post (G.from_region B i s q))^.
Defined.
End Equator.

Section Sorted.
Context {S Q X Y:Type}(B:S->Type)(i:forall s,Q->B s)(F:S->Type)
 (split:X<~>G.glued B i)(local_graph:forall s,F s<~>B s)(include:forall s,F s->X)
 (region:forall s z,split(include s z)=G.region B i s (local_graph s z))
 (post:Join S Q->Y)(f:X->Y)(radial:forall s z,f(include s z)=post(joinl s)).
Let observed:=f o split^-1.
Let back (x:X):observed(split x)=f x:=ap f (eissect split x).
Let move (s:S)(z:F s):= (back (include s z))^ @ ap observed (region s z).
Definition radius (s:S):forall t,observed(G.region B i s t)=post(joinl s):=
 equiv_ind (local_graph s) (fun t=>observed(G.region B i s t)=post(joinl s))
    (fun z=>(move s z)^ @ radial s z).
Definition radius_beta (s:S)(z:F s):radius s (local_graph s z)=(move s z)^ @ radial s z :=
 @equiv_ind_comp _ _ (local_graph s) _ (fun t=>observed(G.region B i s t)=post(joinl s))
   (fun u=>(move s u)^ @ radial s u) z.
Context (angular:forall q,observed(G.equator B i q)=post(joinr q))
 (meridian:forall s q,ap observed (G.from_region B i s q) @ radius s (i s q)=
      angular q @ ap post (jglue s q)^).
Let on_parts:=compare B i post observed angular radius meridian.
Definition on_graph (x:X):f x=post(cone B i (split x)):=(back x)^ @ on_parts(split x).
Definition on_region (s:S)(z:F s):
 on_graph (include s z) @ ap post (ap (cone B i) (region s z)) = radial s z.
Proof.
 pose (p:=region s z). unfold on_graph.
 rewrite <- (ap_compose (cone B i) post p),concat_pp_p.
 rewrite <- (concat_Ap on_parts p),concat_p_pp.
 change (move s z @ radius s (local_graph s z)=radial s z).
 rewrite radius_beta. apply concat_p_Vp.
Defined.
End Sorted.
End RegionalPolarChart.
