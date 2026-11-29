From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** Radial paths on a half of a polygon remain coherent after both its
    vertices and darts are reindexed. *)
Module AngularRelabel.
Section Graph.
Context {V E W D Y:Type} (l r:E->V)(s t:D->W)(edges:E<~>D)(nodes:V<~>W)
 (p:forall e,nodes (l e)=s (edges e))(q:forall e,nodes (r e)=t (edges e)).
Local Notation reindex := (functor_coeq edges nodes p q).
Context (old:Coeq l r->Y)(new:Coeq s t->Y)(same:new o reindex==old)
 (north:Y)(M:V->Type)(prop:forall x,IsHProp(M x))
 (ray:forall x,M x->north=old (coeq x))
 (arc:forall e (a:M(l e))(b:M(r e)),ray _ a @ ap old (cglue e)=ray _ b).
Local Existing Instance prop.
Definition mark (x:W):= {z:hfiber nodes x & M z.1}.
Local Instance unique x : IsHProp(mark x) := _.
Definition put x {y:W}(h:nodes x=y)(a:M x):mark y := ((x;h);a).
Definition origin (x:W)(a:mark x):north=new (coeq x) :=
  ray a.1.1 a.2 @ (same (coeq a.1.1))^ @ ap (new o coeq) a.1.2.
Local Definition label_path {u v:V}(h:nodes u=nodes v):u=v:=equiv_inj nodes h.
Definition unpack (x:V){y:W}(h:nodes x=y)(a:mark y):M x :=
  transport M (label_path (a.1.2 @ h^)) a.2.
Local Definition transfer {A:Type}{b x y u v w z:A}(f:b=x)(g:b=y)(e:x=y)
  (h:u=x)(j:v=y)(m:u=w)(n:v=z)(d:w=z)
  (comm:(m @ d @ n^) @ j=h @ e)(given:f @ e=g):
  (f @ h^ @ m) @ d=g @ j^ @ n.
Proof.
  destruct given, f,e,h,j,m,n. cbn in comm |- *. rewrite !concat_1p, !concat_p1 in comm. exact (concat_1p d @ comm).
Defined.
Local Definition read_dart (e:E):
 ap (new o reindex) (cglue e)=ap (new o coeq) (p e) @ ap new (cglue (edges e)) @ (ap (new o coeq) (q e))^.
Proof.
  refine (ap_compose reindex new _ @ ap (ap new) (functor_coeq_beta_cglue edges nodes p q e) @ _).
  rewrite !ap_pp, !ap_V. rewrite <- (ap_compose coeq new (p e)), <- (ap_compose coeq new (q e)). reflexivity.
Defined.
Local Definition canonical_dart (e:E)(a:M(l e))(b:M(r e)):
 origin _ (put _ (p e) a) @ ap new (cglue (edges e)) = origin _ (put _ (q e) b).
Proof.
  apply (transfer (ray _ a) (ray _ b) (ap old (cglue e)) (same _) (same _)
    (ap (new o coeq) (p e)) (ap (new o coeq) (q e)) (ap new (cglue (edges e)))).
  - exact (whiskerR (read_dart e)^ _ @ concat_Ap same (cglue e)).
  - apply arc.
Defined.
Definition raw_dart (d:D)(a:mark(s d))(b:mark(t d)):
 origin _ a @ ap new (cglue d)=origin _ b.
Proof.
  revert a b. pattern d. apply (equiv_ind edges). intros e a b.
  pose (al:=put _ (p e) (unpack _ (p e) a)).
  pose (bl:=put _ (q e) (unpack _ (q e) b)).
  exact (whiskerR (ap (origin _) (@path_ishprop _ (unique _) a al)) _ @
    canonical_dart e (unpack _ (p e) a) (unpack _ (q e) b) @
    ap (origin _) (@path_ishprop _ (unique _) bl b)).
Defined.
End Graph.
End AngularRelabel.
