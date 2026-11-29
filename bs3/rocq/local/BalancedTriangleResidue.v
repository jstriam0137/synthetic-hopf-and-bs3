Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require BalancedOctahedral.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Module BalancedTriangleResidue.
Module P:=BalancedOctahedral.BalancedOctahedral.
Local Ltac associate := repeat rewrite grp_assoc; reflexivity.
Local Definition sq {G:Group}(x:G) := x*x.

Local Definition sandwich_twice {G:Group}(a b e:G)(cent:e*a=a*e)
  (rel:(a*b)*a=e*b) : (sq a*b)*sq a=sq e*b.
Proof.
  transitivity ((a*((a*b)*a))*a); [unfold sq; associate|].
  rewrite rel. transitivity (((e*a)*b)*a).
  - rewrite cent. associate.
  - transitivity (e*((a*b)*a)); [associate|]. rewrite rel. unfold sq. associate.
Defined.

(** With the braid normalized, the remaining balanced discrepancy is e.
    The triangle discrepancy at C=Z Y X is precisely its fifth power. *)
Section Residue.
Context {G:Group}(x y e:G)(cent:forall g,e*g=g*e)
  (braid:(x*y)*x=(y*x)*y)(invrel:(x*(y*y))*x=e*(y*y)).
Let delta:=(x*y)*x.
Let p:=sq x.
Let q:=sq y.
Let z:=sq p.
Let c:=z*(y*x).

Local Definition other : (y*p)*y=e*p.
Proof.
  assert (fixed:grp_conj delta e=e) by exact
    ((ap (fun u=>u*inv delta) (cent delta)^) @ grp_inv_gg_V e delta).
  pose proof (ap (grp_conj delta) invrel) as h.
  rewrite !grp_homo_op,(P.swap_x x y braid),(P.swap_y x y braid),fixed in h. exact h.
Defined.
Local Definition pq : (p*q)*p=sq e*q := sandwich_twice x q e (cent x) invrel.
Local Definition qp : (q*p)*q=sq e*p := sandwich_twice y p e (cent y) other.
Local Definition central_square (v:G) : sq e*v=v*sq e :=
  (grp_commutes_op v e e (cent v)^ (cent v)^)^.
Local Definition same_fourth : z=sq q.
Proof.
  apply (grp_cancelL (sq e))^-1.
  transitivity ((sq e*p)*p); [unfold z,sq; associate|]. rewrite <-qp.
  transitivity (q*((p*q)*p)); [associate|]. rewrite pq.
  transitivity ((q*sq e)*q); [associate|].
  rewrite <-(central_square q). unfold sq. associate.
Defined.
Local Definition twice_fourth : z*z=sq(sq e).
Proof.
  apply (grp_cancelR q)^-1.
  transitivity ((z*q)*z).
  - rewrite same_fourth. unfold sq. associate.
  - exact (sandwich_twice p q (sq e) (central_square p) pq).
Defined.
Local Definition z_x : z*x=x*z.
Proof. unfold z,p,sq. associate. Defined.
Local Definition z_y : z*y=y*z.
Proof. rewrite same_fourth. unfold q,sq. associate. Defined.
Local Definition z_delta : z*delta=delta*z :=
  grp_commutes_op z (x*y) x (grp_commutes_op z x y z_x z_y) z_x.
Local Definition double_delta : delta*delta=e*z.
Proof.
  transitivity ((x*((y*p)*y))*x); [unfold delta,p,sq; associate|].
  rewrite other. transitivity (((e*x)*p)*x).
  - rewrite (cent x). associate.
  - unfold z,p,sq. associate.
Defined.
Definition fifth : (x*c)*(x*c)=(sq(sq e)*e)*z.
Proof.
  assert (h:x*c=z*delta).
  { unfold c,delta. transitivity ((x*z)*(y*x)); [associate|].
    rewrite <-z_x. associate. }
  rewrite h,(P.regroup z z delta delta z_delta^),twice_fourth,double_delta.
  apply grp_assoc.
Defined.
End Residue.

Local Definition pull_central {G:Group}(a b v:G)(q:v*a=a*v) :
  a*(v*b)=v*(a*b) :=
  grp_assoc a v b @ ap (fun t=>t*b) q^ @ (grp_assoc v a b)^.
Local Definition normalize_braid {G:Group}(x y d:G)(cen:forall g,d*g=g*d)
  (rel:(x*y)*x=d*((y*x)*y)) :
  (x*(d*y))*x=((d*y)*x)*(d*y).
Proof.
  rewrite (pull_central x y d (cen x)),<-(grp_assoc d (x*y) x),rel,
    <-(grp_assoc d y x),(P.regroup d d (y*x) y (cen (y*x))^). apply grp_assoc.
Defined.
Local Definition half_fifth {G:Group}(e m:G)(comm:e*m=m*e)
  (h:sq(sq e)*e=sq m) : sq(m*inv(sq e))=e.
Proof.
  assert (cm: m*sq e=sq e*m) by exact (grp_commutes_op m e e comm^ comm^).
  assert (shift:sq(sq e)*e=e*sq(sq e)) by (unfold sq; associate).
  change ((m*inv(sq e))*(m*inv(sq e))=e).
  rewrite (P.regroup m m (inv(sq e)) (inv(sq e)) (grp_commutes_inv m (sq e) cm)^).
  change (sq m * (inv(sq e)*inv(sq e))=e).
  rewrite <-h,shift,<-(grp_inv_op (sq e) (sq e)). apply grp_inv_gg_V.
Defined.

Section ExistingResidue.
Context {A:AbGroup}{G:Group}(k:GroupHomomorphism A G)
  (central:forall a g,k a*g=g*k a)(q:GroupHomomorphism G BinaryOctahedral.BinaryOctahedral.group)
  (vertical:forall a,q(k a)=mon_unit)
  (kernel:forall g,q g=mon_unit -> {a:A & k a=g}).

Local Definition discrepancy {s t:G}(p:q s=q t) : {a:A & s=k a*t}.
Proof.
  assert (z:q (s*inv t)=mon_unit).
  { rewrite grp_homo_op,grp_homo_inv,p. apply grp_inv_r. }
  destruct (kernel _ z) as [a h]. exists a.
  exact ((grp_inv_gV_g s t)^ @ ap (fun u=>u*t) h^).
Defined.

(** The original triangle witness supplies lifts of a,c and a half of
    (ac)^2/a^4. This gives a section through the balanced presentation. *)
Definition split_triangle (x c:G)(qx:q x=BinaryOctahedral.BinaryOctahedral.a)(qc:q c=BinaryOctahedral.BinaryOctahedral.c)
  (h:A)(half:(x*c)*(x*c)=k(h*h)*sq(sq x)) :
  {j:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group G & forall g,q(j g)=g}.
Proof.
  pose (z:=sq(sq x)). pose (y:=(z*c)*inv x).
  assert (qy:q y=P.second).
  { unfold y,z,sq. rewrite !grp_homo_op,grp_homo_inv,qx,qc. reflexivity. }
  assert (qb:q((x*y)*x)=q((y*x)*y)).
  { rewrite (grp_homo_op q (x*y) x),(grp_homo_op q (y*x) y),
      (grp_homo_op q x y),(grp_homo_op q y x),qx,qy. exact P.table_braid. }
  destruct (discrepancy qb) as [d hd]. pose (b:=k d*y).
  assert (qab:q b=P.second).
  { unfold b. rewrite grp_homo_op,vertical,grp_unit_l. exact qy. }
  pose (braid:=normalize_braid x y (k d) (central d) hd).
  assert (qi:q((x*(b*b))*x)=q(b*b)).
  { rewrite (grp_homo_op q (x*(b*b)) x),(grp_homo_op q x (b*b)),
      (grp_homo_op q b b),qx,qab. exact P.table_inversion. }
  destruct (discrepancy qi) as [e he].
  pose (c':=z*(b*x)).
  assert (qp:q c'=q c).
  { unfold c'. rewrite (grp_homo_op q z (b*x)),(grp_homo_op q b x),qab,qx,qc.
    unfold z,sq. rewrite !grp_homo_op,qx. reflexivity. }
  destruct (discrepancy qp) as [a ha].
  assert (m:sq(sq(k e))*(k e)=sq(k(a*h))).
  { apply (grp_cancelR z)^-1.
    refine ((fifth x b (k e) (central e) braid he)^ @ _).
    change ((x*c')*(x*c')=sq(k(a*h))*z).
    rewrite ha,(pull_central x c (k a) (central a x)),
      (P.regroup (k a) (k a) (x*c) (x*c) (central a (x*c))^),half.
    change ((k a*k a)*(k(h*h)*z)=(k(a*h)*k(a*h))*z).
    rewrite (grp_homo_op k a h),(grp_homo_op k h h),
      (P.regroup (k a) (k a) (k h) (k h) (central h (k a))).
    apply grp_assoc. }
  pose (root:=(a*h)*inv(e*e)).
  refine (P.split_given_half k central q vertical kernel x b qx qab root _).
  refine (he @ ap (fun t=>t*(b*b)) _). symmetry.
  rewrite (grp_homo_op k root root). unfold root.
  rewrite (grp_homo_op k (a*h) (inv(e*e))),grp_homo_inv,(grp_homo_op k e e).
  exact (half_fifth (k e) (k(a*h)) (central e _) m).
Defined.
End ExistingResidue.
End BalancedTriangleResidue.
