Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require TriangleRewriting BinaryTriangleDetection.
Require Import CentralWordPaths CentralShifts.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Module BalancedOctahedral.

(** The balanced presentation of the binary octahedral group used by
    Tomoda and Zvengrowski, section 4.2. *)
Definition second : BinaryOctahedral.BinaryOctahedral.group := BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.elt 0 0 4) BinaryOctahedral.BinaryOctahedral.c) (BinaryOctahedral.BinaryOctahedral.inverse BinaryOctahedral.BinaryOctahedral.a).
Definition table_braid : BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.a second) BinaryOctahedral.BinaryOctahedral.a
  = BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.multiply second BinaryOctahedral.BinaryOctahedral.a) second := 1.
Definition table_inversion : BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.a (BinaryOctahedral.BinaryOctahedral.multiply second second)) BinaryOctahedral.BinaryOctahedral.a
  = BinaryOctahedral.BinaryOctahedral.multiply second second := 1.

Local Ltac associate := repeat rewrite grp_assoc; reflexivity.
Local Definition regroup {G:Group}(s t x y:G)(comm:x*t=t*x) :
  (s*x)*(t*y)=(s*t)*(x*y).
Proof.
  transitivity ((s*(x*t))*y); [associate|]. rewrite comm. associate.
Defined.
Local Definition square {G:Group}(v:G) := v*v.
Local Definition twice {G:Group}(a b:G)(h:(a*b)*a=b) :
  (square a*b)*square a=b.
Proof.
  transitivity ((a*((a*b)*a))*a); [unfold square; associate|].
  rewrite h. exact h.
Defined.
Local Definition conjugates {G:Group}(s a b:G)(p:s*a=b*s) :
  grp_conj s a=b := ap (fun u=>u*inv s) p @ grp_inv_gg_V b s.

Section Presentation.
Context {G:Group}(x y:G)(braid:(x*y)*x=(y*x)*y)(inversion:(x*square y)*x=square y).
Let delta:=(x*y)*x.
Local Definition swap_x : grp_conj delta x=y.
Proof.
  apply conjugates. transitivity (((y*x)*y)*x).
  - exact (ap (fun u=>u*x) braid).
  - unfold delta. associate.
Defined.
Local Definition swap_y : grp_conj delta y=x.
Proof.
  apply conjugates. transitivity (x*((y*x)*y)).
  - unfold delta. associate.
  - exact (ap (fun u=>x*u) braid^).
Defined.
Local Definition inverted : (y*square x)*y=square x.
Proof.
  pose proof (ap (grp_conj delta) inversion) as h.
  unfold square in *. rewrite !grp_homo_op,swap_x,swap_y in h. exact h.
Defined.
Let p:=square x.
Let q:=square y.
Let z:=square p.
Local Definition pqp : (p*q)*p=q := twice x q inversion.
Local Definition qpq : (q*p)*q=p := twice y p inverted.
Local Definition same_fourth : z=square q.
Proof.
  change (p*p=q*q).
  refine (ap (fun u=>u*p) qpq^ @ _).
  transitivity (q*((p*q)*p)); [associate|].
  exact (ap (fun u=>q*u) pqp).
Defined.
Local Definition half_turn : z*z=mon_unit.
Proof.
  apply (grp_cancelR q)^-1. rewrite grp_unit_l.
  transitivity ((z*q)*z).
  - rewrite same_fourth. unfold square. associate.
  - exact (twice p q pqp).
Defined.
Local Definition commutes_x : z*x=x*z.
Proof. unfold z,p,square. associate. Defined.
Local Definition commutes_y : z*y=y*z.
Proof. rewrite same_fourth. unfold q,square. associate. Defined.
Let w:=y*x.
Let c:=z*w.
Local Definition commutes_w : z*w=w*z :=
  grp_commutes_op z y x commutes_y commutes_x.
Local Definition commutes_c : z*c=c*z :=
  grp_commutes_op z z w 1 commutes_w.
Local Definition half_delta : delta*delta=z.
Proof.
  transitivity ((x*((y*p)*y))*x); [unfold p,delta,square; associate|].
  rewrite inverted. unfold z,p,square. associate.
Defined.
Local Definition cube_w : (w*w)*w=z.
Proof.
  transitivity (((y*x)*y)*delta); [unfold delta,w; associate|].
  exact (ap (fun v=>v*delta) braid^ @ half_delta).
Defined.
Local Definition cube_c : (c*c)*c=mon_unit.
Proof.
  unfold c. rewrite (regroup z z w w commutes_w^),half_turn,grp_unit_l.
  transitivity ((mon_unit*z)*((w*w)*w)).
  - rewrite grp_unit_l.
    refine ((grp_assoc (w*w) z w) @ _).
    rewrite <- (grp_commutes_op z w w commutes_w commutes_w). symmetry; apply grp_assoc.
  - rewrite grp_unit_l,cube_w. exact half_turn.
Defined.
Local Definition commutes_delta : z*delta=delta*z :=
  grp_commutes_op z (x*y) x (grp_commutes_op z x y commutes_x commutes_y) commutes_x.
Local Definition turn_cycle : (x*c)*(x*c)=z.
Proof.
  assert (h:x*c=z*delta).
  { unfold c,w,delta. transitivity ((x*z)*(y*x)); [associate|].
    rewrite <-commutes_x. associate. }
  rewrite h,(regroup z z delta delta commutes_delta^),half_turn,grp_unit_l.
  exact half_delta.
Defined.
Definition hom : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group G :=
  TriangleRewriting.binary_triangle_hom x c z 1 cube_c turn_cycle half_turn commutes_x commutes_c.
Definition at_turn : hom BinaryOctahedral.BinaryOctahedral.a=x := grp_unit_r x.
Definition at_cycle : hom BinaryOctahedral.BinaryOctahedral.c=z*(y*x) := grp_unit_r c.
End Presentation.

Section CentralExtension.
Context {A:AbGroup}{E:Group}(k:GroupHomomorphism A E)
  (central:forall v g,k v*g=g*k v)(q:GroupHomomorphism E BinaryOctahedral.BinaryOctahedral.group)
  (vertical:forall v,q(k v)=mon_unit).
Context (x y:E)(qx:q x=BinaryOctahedral.BinaryOctahedral.a)(qy:q y=second).
Context (d h:A)(braid_error:(x*y)*x=k d*((y*x)*y))
  (inversion_error:(x*(y*y))*x=k (h*h)*(y*y)).

(** Translating the two lifts by s,t changes the braid discrepancy by
    s-t and the inversion discrepancy by 2s. *)
Let s:=inv h.
Let t:=s*d.
Let xx:=k s*x.
Let yy:=k t*y.
Let x_weight : weighted k s xx x := idpath.
Let y_weight : weighted k t yy y := idpath.
Local Notation compose_weight := (weight_product k central).

Local Definition corrected_braid : (xx*yy)*xx=(yy*xx)*yy.
Proof.
  pose (left:=weight_cat k (compose_weight (compose_weight x_weight y_weight) x_weight)
    braid_error).
  pose (right:=compose_weight (compose_weight y_weight x_weight) y_weight).
  refine (left @ _ @ right^). apply (ap (fun v=>k v*((y*x)*y))).
  rewrite <- (grp_assoc (s*t) s d), (abgroup_commutative A s t). reflexivity.
Defined.
Local Definition corrected_inversion : (xx*square yy)*xx=square yy.
Proof.
  pose (right:=compose_weight y_weight y_weight).
  pose (left:=weight_cat k (compose_weight (compose_weight x_weight right) x_weight)
    inversion_error).
  refine (left @ _ @ right^). apply (ap (fun v=>k v*(y*y))).
  transitivity ((t*t)*((s*s)*(h*h))).
  - rewrite (abgroup_commutative A s (t*t)). associate.
  - change ((t*t)*((inv h*inv h)*(h*h))=t*t).
    rewrite <- (grp_inv_op h h),grp_inv_l,grp_unit_r. reflexivity.
Defined.

Local Definition lifts_turn : q xx=BinaryOctahedral.BinaryOctahedral.a.
Proof. unfold xx. rewrite grp_homo_op,vertical,grp_unit_l. exact qx. Defined.
Local Definition lifts_second : q yy=second.
Proof. unfold yy. rewrite grp_homo_op,vertical,grp_unit_l. exact qy. Defined.

Definition splitting : {j:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group E & forall g,q(j g)=g}.
Proof.
  pose (j:=hom xx yy corrected_braid corrected_inversion).
  exists j. apply (BinaryTriangleDetection.BinaryTriangleDetection.homs_on_generators
    (grp_homo_compose q j) (@grp_homo_id BinaryOctahedral.BinaryOctahedral.group)).
  - change (q(j BinaryOctahedral.BinaryOctahedral.a)=BinaryOctahedral.BinaryOctahedral.a).
    exact (ap q (at_turn xx yy corrected_braid corrected_inversion) @ lifts_turn).
  - change (q(j BinaryOctahedral.BinaryOctahedral.c)=BinaryOctahedral.BinaryOctahedral.c).
    refine (ap q (at_cycle xx yy corrected_braid corrected_inversion) @ _).
    unfold square. rewrite (grp_homo_op q ((xx*xx)*(xx*xx)) (yy*xx)),
      (grp_homo_op q (xx*xx) (xx*xx)),(grp_homo_op q xx xx),
      (grp_homo_op q yy xx),lifts_turn,lifts_second. reflexivity.
Defined.
End CentralExtension.

Section OneDefect.
Context {A:AbGroup}{E:Group}(k:GroupHomomorphism A E)
  (central:forall v g,k v*g=g*k v)(q:GroupHomomorphism E BinaryOctahedral.BinaryOctahedral.group)
  (vertical:forall v,q(k v)=mon_unit)
  (kernel:forall g,q g=mon_unit -> {v:A & k v=g}).
Context (x y:E)(qx:q x=BinaryOctahedral.BinaryOctahedral.a)(qy:q y=second).

(** In a central extension the braid discrepancy is automatically
    vertical. Only a half of the inversion discrepancy is needed. *)
Definition split_given_half (h:A)(half:(x*(y*y))*x=k (h*h)*(y*y)) :
  {j:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group E & forall g,q(j g)=g}.
Proof.
  pose (p:=(x*y)*x). pose (r:=(y*x)*y).
  assert (in_kernel:q(p*inv r)=mon_unit).
  { unfold p,r. rewrite grp_homo_op,grp_homo_inv,!grp_homo_op,qx,qy.
    change (BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.a second) BinaryOctahedral.BinaryOctahedral.a)
      (BinaryOctahedral.BinaryOctahedral.inverse (BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.multiply second BinaryOctahedral.BinaryOctahedral.a) second))=BinaryOctahedral.BinaryOctahedral.identity).
    rewrite table_braid. apply (@grp_inv_r BinaryOctahedral.BinaryOctahedral.group). }
  destruct (kernel _ in_kernel) as [d hd].
  refine (splitting k central q vertical x y qx qy d h _ half).
  exact ((grp_inv_gV_g p r)^ @ ap (fun v=>v*r) hd^).
Defined.
End OneDefect.
End BalancedOctahedral.
