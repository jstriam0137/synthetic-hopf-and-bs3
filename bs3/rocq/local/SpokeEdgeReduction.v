From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require SharedAngularCode.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SpokeEdgeReduction.
Section Labels.
Context {D:Type}.
Local Notation tag := (Bool+D)%type.
Local Notation ray := (@IncidenceFans.IncidenceFans.ray D).
Local Notation ok := (@IncidenceFans.IncidenceFans.member D).
Local Notation spoke := (@IncidenceFans.IncidenceFans.spoke D).
Definition adjacent (x y:tag):Type :=
 match x,y with inl n,inl m=>n=m | inr a,inr b=>a=b | _,_=>Unit end.
Definition arc (x y:tag):adjacent x y->ray x=ray y.
Proof.
 destruct x as [n|a],y as [m|b];cbn.
 - exact (ap joinl).
 - exact (fun _=>jglue n b).
 - exact (fun _=>(jglue m a)^).
 - exact (ap joinr).
Defined.
Definition radial {setD:IsHSet D}(n:Bool)(x y:tag)(e:adjacent x y)(u:ok n x)(v:ok n y):
 spoke n x u @ arc x y e=spoke n y v.
Proof.
 destruct x as [i|a],y as [j|b];cbn in *.
 - refine ((ap_pp joinl u e)^ @ ap (ap joinl) (path_ishprop _ _)).
 - destruct u. apply concat_1p.
 - destruct v. apply concat_pV.
 - destruct e. apply concat_p1.
Defined.
End Labels.
Section Graph.
Context `{Funext}{V E D:Type} `{IsHSet D} (l r:E->V)(read:Coeq l r->Join Bool D).
Local Notation ray := (@IncidenceFans.IncidenceFans.ray D).
Context (c:SharedAngularCode.SharedAngularCode.code l r read)
 (inc:forall e,adjacent (c(l e)).1 (c(r e)).1).
Local Notation h e := (arc (c(l e)).1 (c(r e)).1 (inc e)).
Definition drawing : Coeq l r->Join Bool D :=
 @Coeq_rec _ _ l r _ (fun x=>ray (c x).1) (fun e=>h e).
Definition authorized (e:E) := {n:Bool & {half:AngularSector.AngularSector.sector l r read (joinl n) &
  SharedAngularCode.SharedAngularCode.valid l r read c n half *
  (AngularSector.AngularSector.member half (l e) * AngularSector.AngularSector.member half (r e))}}%type.
Context (one:IsTrunc 1 (Join Bool D))(hit:forall e,merely (authorized e)).
Local Definition square {Y:Type}{o' u v x y:Y}(l0:o'=u)(r0:o'=v)(a:u=x)(b:v=y)(p:u=v)(q:x=y)
 (s:l0@p=r0)(t:(l0@a)@q=r0@b):p@b=a@q.
Proof. destruct p,s,a,b,l0. exact t^. Defined.
Definition on_edge (e:E):ap read (cglue e) @ (c(r e)).2=(c(l e)).2 @ h e.
Proof.
 pose proof (hit e) as z. strip_truncations. destruct z as [n [half [valid [m k]]]].
 destruct (valid (l e) m) as [u h0]. destruct (valid (r e) k) as [v j].
 refine (square _ _ _ _ _ _ (AngularSector.AngularSector.commute half e m k) _).
 exact (whiskerR h0 _ @ radial n _ _ (inc e) u v @ j^).
Defined.
Definition normalizes:read==drawing.
Proof.
 snapply Coeq_ind;[exact (fun x=>(c x).2)|].
 intro e. refine (@transport_paths_FlFr _ _ read drawing _ _ _ _ @ _).
 apply moveR_Vp_p_inv. exact (on_edge e @ whiskerL _ (@Coeq_rec_beta_cglue _ _ l r _ (fun x=>ray (c x).1) (fun e=>h e) e)^).
Defined.
Definition at_node (v:V):normalizes (coeq v)=(c v).2:=1.
End Graph.
End SpokeEdgeReduction.
