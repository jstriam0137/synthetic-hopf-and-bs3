From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Section Product.
Context {G X Y V W:Group}(q:GroupHomomorphism X G)(r:GroupHomomorphism Y G)
 (p:GroupHomomorphism X Y)(over:forall x,r(p x)=q x)
 (l:GroupHomomorphism W Y)(kernel:forall y,r y=mon_unit->{w:W & l w=y}).
Definition lift_discrepancy (x:X)(y:Y)(same:q x=r y):{v:W & l v*p x=y}.
Proof.
 pose (a:=y*inv(p x)).
 assert (zero:r a=mon_unit) by exact (grp_homo_op r y (inv(p x)) @
   ap (fun h=>r y*h) (grp_homo_inv r _ @ ap inv (over x @ same)) @ grp_inv_r (r y)).
 destruct (kernel a zero) as [v eqv]. exact (v;ap (fun t=>t*p x) eqv @ grp_inv_gV_g y (p x)).
Defined.
End Product.
Section Pair.
Context {G X Y1 Y2 V W1 W2:Group}(q:GroupHomomorphism X G)
 (r1:GroupHomomorphism Y1 G)(r2:GroupHomomorphism Y2 G)
 (p1:GroupHomomorphism X Y1)(p2:GroupHomomorphism X Y2)
 (over1:forall x,r1(p1 x)=q x)(over2:forall x,r2(p2 x)=q x)
 (k:GroupHomomorphism V X)(l1:GroupHomomorphism W1 Y1)(l2:GroupHomomorphism W2 Y2)
 (ker1:forall y,r1 y=mon_unit->{w:W1 & l1 w=y})(ker2:forall y,r2 y=mon_unit->{w:W2 & l2 w=y})
 (vertical:forall v,q(k v)=mon_unit)
 (combine:W1->W2->V)(left:forall w z,p1(k(combine w z))=l1 w)(right:forall w z,p2(k(combine w z))=l2 z)
 (sur:forall g,merely(hfiber q g)).
Definition simultaneous_lift (g:G)(y1:Y1)(y2:Y2)(eq1:r1 y1=g)(eq2:r2 y2=g):
 merely {x:X & (q x=g) * ((p1 x=y1)*(p2 x=y2))}%type.
Proof.
 pose proof (sur g) as u. strip_truncations. destruct u as [x proj].
 destruct (lift_discrepancy q r1 p1 over1 l1 ker1 x y1 (proj @ eq1^)) as [w hw].
 destruct (lift_discrepancy q r2 p2 over2 l2 ker2 x y2 (proj @ eq2^)) as [z hz].
 apply tr. exists (k(combine w z)*x). split.
 - exact (grp_homo_op q _ _ @ ap011 (.*.) (vertical _) proj @ grp_unit_l g).
 - split.
   + exact (grp_homo_op p1 _ _ @ ap (fun t=>t*p1 x) (left w z) @ hw).
   + exact (grp_homo_op p2 _ _ @ ap (fun t=>t*p2 x) (right w z) @ hz).
Defined.
End Pair.
