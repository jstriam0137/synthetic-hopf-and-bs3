From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require RegionalPolarChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module RegionalRimTransfer.
(** Move the meridian comparison through the square identifying the two
    copies of the equator in the sorted cap graph. *)
Section Square.
Context {X Z B Y:Type}(f:X->Y)(k:Z->Y)(split:X->Z)(back:k o split==f)
 (reg:B->Z){center:Y}(rho:forall t,k(reg t)=center).
Let move (x:X){v:Z}(w:split x=v):=(back x)^ @ ap k w.
Definition transfer {x0 x:X}(same:x0=x){t0 t:B}(inside:t0=t){u:Z}
 (c:split x0=reg t0)(w:split x=u)(seam:u=reg t)
 (square:(ap split same^ @ c) @ ap reg inside=w @ seam)
 (r0:f x0=center)(radial:move x0 c @ rho t0=r0)
 {z:Y}(h:f x=z)(l:z=center)(meridian:ap f same^ @ r0=h @ l):
 ap k seam @ rho t=(move x w)^ @ h @ l.
Proof.
 destruct same,inside. cbn [ap inverse] in square,meridian.
 rewrite concat_1p,concat_p1 in square. rewrite concat_1p in meridian.
 rewrite concat_pp_p. apply moveL_Vp.
 refine (concat_p_pp _ _ _ @ _).
 assert (s:move x0 w @ ap k seam=move x0 c).
 { unfold move. rewrite concat_pp_p,<-ap_pp,<-square. reflexivity. }
 exact (whiskerR s _ @ radial @ meridian).
Defined.
End Square.
Section Region.
Local Notation G:=CapGluing.CapGluing.glued.
Local Notation E:=CapGluing.CapGluing.equator.
Local Notation R:=CapGluing.CapGluing.region.
Local Notation J:=CapGluing.CapGluing.from_region.
Local Notation radius:=RegionalPolarChart.RegionalPolarChart.radius.
Context {S Q X Y:Type}(B:S->Type)(i:forall s,Q->B s)(F:S->Type)
 (split:X<~>G B i)(local_graph:forall s,F s<~>B s)(include:forall s,F s->X)
 (region:forall s z,split(include s z)=R B i s (local_graph s z))
 (post:Join S Q->Y)(f:X->Y)(radial:forall s z,f(include s z)=post(joinl s)).
Let observed:=f o split^-1.
Let back (x:X):observed(split x)=f x:=ap f (eissect split x).
Context (rim:Q->X)(local_rim:forall s,Q->F s)
 (outside:forall q,split(rim q)=E B i q)
 (inside:forall s q,local_graph s (local_rim s q)=i s q)
 (included:forall s q,include s (local_rim s q)=rim q)
 (square:forall s q,(ap split (included s q)^ @ region s (local_rim s q)) @
     ap (R B i s) (inside s q)=outside q @ J B i s q)
 (h:forall q,f(rim q)=post(joinr q))
 (m:forall s q,ap f (included s q)^ @ radial s (local_rim s q)
      =h q @ ap post (jglue s q)^).
Definition angular (q:Q):observed(E B i q)=post(joinr q):=
 ((back(rim q))^ @ ap observed (outside q))^ @ h q.
Definition meridian (s:S)(q:Q):
 ap observed (J B i s q) @ radius B i F split local_graph include region post f radial s (i s q)
   =angular q @ ap post (jglue s q)^.
Proof.
 refine (transfer f observed split back (R B i s)
   (radius B i F split local_graph include region post f radial s)
   (included s q) (inside s q) (region s (local_rim s q)) (outside q) (J B i s q)
   (square s q) (radial s (local_rim s q)) _ (h q) (ap post (jglue s q)^) (m s q)).
 rewrite RegionalPolarChart.RegionalPolarChart.radius_beta. apply concat_p_Vp.
Defined.
End Region.
End RegionalRimTransfer.
