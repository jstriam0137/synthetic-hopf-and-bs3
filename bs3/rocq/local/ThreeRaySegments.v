From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module ThreeRaySegments.
Definition labels (N A D:Type):= (N+(A+D))%type.
Definition space (N A D:Type):= Join N (Join A D).
Definition ray {N A D}(z:labels N A D):space N A D :=
 match z with inl n=>joinl n | inr (inl a)=>joinr (joinl a) | inr (inr d)=>joinr (joinr d) end.
Definition adjacent {N A D}(x y:labels N A D):Type :=
 match x,y with inl n,inl m=>n=m | inr(inl a),inr(inl b)=>a=b | inr(inr d),inr(inr e)=>d=e | _,_=>Unit end.
Definition adjacent_prop {N A D} {hN:IsHSet N}{hA:IsHSet A}{hD:IsHSet D}(x y:labels N A D):IsHProp(adjacent x y).
Proof. destruct x as [n|[a|d]],y as [m|[b|e]];exact _. Defined.
Definition segment {N A D}(x y:labels N A D):adjacent x y->ray x=ray y.
Proof.
 destruct x as [n|[a|d]],y as [m|[b|e]];cbn.
 - exact (ap joinl).
 - exact (fun _=>jglue n (joinl b)).
 - exact (fun _=>jglue n (joinr e)).
 - exact (fun _=>(jglue m (joinl a))^).
 - exact (ap (fun a:A=>@joinr N (Join A D) (joinl a))).
 - exact (fun _=>ap joinr (jglue a e)).
 - exact (fun _=>(jglue m (joinr d))^).
 - exact (fun _=>ap joinr (jglue b d)^).
 - exact (ap (fun d:D=>@joinr N (Join A D) (joinr d))).
Defined.

Section Change.
Context {N A D N' A' D':Type}(f:N->N')(g:A->A')(h:D->D').
Definition on_labels:labels N A D->labels N' A' D':=functor_sum f (functor_sum g h).
Definition projection:space N A D->space N' A' D':=functor_join f (functor_join g h).
Definition vertex (x:labels N A D):projection (ray x)=ray (on_labels x).
Proof. destruct x as [n|[a|d]];reflexivity. Defined.
Definition image {hN:IsHSet N'}{hA:IsHSet A'}{hD:IsHSet D'}
 (x y:labels N A D)(s:adjacent x y)(t:adjacent (on_labels x) (on_labels y)):
 ap projection (segment x y s) @ vertex y=vertex x @ segment (on_labels x) (on_labels y) t.
Proof.
 destruct x as [n|[a|d]],y as [m|[b|e]];cbn [segment vertex].
 all: try (destruct s; assert (p:t=1) by apply path_ishprop; destruct p^; reflexivity).
 all: refine (concat_p1 _ @ _ @ (concat_1p _)^).
 - exact (functor_join_beta_jglue f (functor_join g h) n (joinl b)).
 - exact (functor_join_beta_jglue f (functor_join g h) n (joinr e)).
 - exact (ap_V projection _ @ ap inverse (functor_join_beta_jglue f (functor_join g h) m (joinl a))).
 - refine ((ap_compose (@joinr N (Join A D)) projection (jglue a e))^ @ ap_compose (functor_join g h) (@joinr N' (Join A' D')) (jglue a e) @ _).
   exact (ap (ap (@joinr N' (Join A' D'))) (functor_join_beta_jglue g h a e)).
 - exact (ap_V projection _ @ ap inverse (functor_join_beta_jglue f (functor_join g h) m (joinr d))).
 - refine ((ap_compose (@joinr N (Join A D)) projection (jglue b d)^)^ @ ap_compose (functor_join g h) (@joinr N' (Join A' D')) (jglue b d)^ @ _).
   exact (ap (ap (@joinr N' (Join A' D'))) (ap_V (functor_join g h) _ @ ap inverse (functor_join_beta_jglue g h b d))).
Defined.
End Change.

Definition bound {N A D}(n:N)(a:A)(d:D)(x:labels N A D):Type :=
 match x with inl k=>k = n | inr(inl v)=>v = a | inr(inr u)=>u = d end.
Definition same_face {N A D}(n:N)(a:A)(d:D)(x y:labels N A D):bound n a d x->bound n a d y->adjacent x y.
Proof. destruct x as [k|[v|u]],y as [l|[w|s]];cbn;intros i j;try exact tt;exact (i @ j^). Defined.
Definition shape {N A D}(x:labels N A D):labels Unit Unit Unit:=on_labels (const tt) (const tt) (const tt) x.
Definition mark {N A D}(n:N)(a:A)(d:D)(x:labels N A D)(b:bound n a d x):
 on_labels (const n) (const a) (const d) (shape x)=x.
Proof. destruct x as [u|[v|w]];destruct b;reflexivity. Defined.
End ThreeRaySegments.
