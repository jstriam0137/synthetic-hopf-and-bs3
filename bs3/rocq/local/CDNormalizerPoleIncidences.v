(** Change the two incidence markings of a fixed column before reading
    it.  Both the path of the column and the path of its observation
    use the same selected markings. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDCarrierDoubleRead CDNormalizerCarrierRead.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerPoleIncidences.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Import CDCarrierColumnInduction.CDCarrierColumnInduction.
Local Definition change2 {A B T V:Type}(m:A->B->T)(s:A->B->V)(obs:T->V)
  (v:forall a b,s a b=obs (m a b)){a a':A}{b b':B}(p:a=a')(q:b=b')
  {x:T}(r:m a' b'=x):
  v a b @ ap obs (ap011 m p q @ r) = ap011 s p q @ (v a' b' @ ap obs r).
Proof. destruct p,q,r. cbn. exact (concat_p1 _ @ (concat_1p _)^ @ ap (concat 1) (concat_p1 _)^). Defined.
Section Incidence.
Context {A T V:Type}(s:shape A T)(f:T->V)(d:col s)(a b:A)
  (l:forall i,f(s0 s i)=f(s1 s i))(p:forall i,f(s0 s i)=f(sy s))(q:forall i,f(s1 s i)=f(sz s))
  (h:forall i,ap f (sl s i)=l i).
Let pc:=forall i,ap f (sp s i)=p i.
Let qc:=forall i,ap f (sq s i)=q i.
Let c (j:pc)(k:qc):=Build_chart s f l p q h j k.
Let target_shape:=Build_shape (f o s0 s) (f o s1 s) (f(sy s)) (f(sz s)) l p q.
Let columns (x:pc)(y:qc):col target_shape:=mapped (c x y) d.
Let images (x:pc)(y:qc):observation target_shape a b:=push (c x y) a b (observe s a b d).
Definition rebased {j j':pc}{k k':qc}(jp:j=j')(kq:k=k'){v:col target_shape}
  (w:mapped (c j' k') d=v):
  reads (c j k) a b d @ ap (observe target_shape a b)
    (ap011 columns jp kq @ w)
  = ap011 images jp kq @
    (reads (c j' k') a b d @ ap (observe target_shape a b) w):=
  change2 columns images
    (observe target_shape a b) (fun x y=>reads (c x y) a b d) jp kq w.
Context {FE:Funext}
  (jr:forall i,ap f (sp s i) @ 1=p i)(kr:forall i,ap f (sq s i) @ 1=q i).
Let j0 (i:A):=(concat_p1 _)^ @ jr i.
Let k0 (i:A):=(concat_p1 _)^ @ kr i.
Definition same_reader:
  CDNormalizerCarrierRead.CDNormalizerCarrierRead.mapped_back f 1 1 h jr kr d a b=
    reads (c j0 k0) a b d.
Proof. reflexivity. Defined.
Definition at_vertex {j':pc}{k':qc}(jp:j0=j')(kq:k0=k'){v:col target_shape}
  (w:mapped (c j' k') d=v):
  (ap idmap (CDNormalizerCarrierRead.CDNormalizerCarrierRead.mapped_back f 1 1 h jr kr d a b) @ 1) @
    ap (observe target_shape a b) ((((C.at_vertex f h jr kr d @ ap011 columns jp kq) @ w)^)^)
  = ap011 images jp kq @ (reads (c j' k') a b d @ ap (observe target_shape a b) w).
Proof. rewrite ap_idmap,concat_p1,inv_V,same_reader. unfold C.at_vertex. rewrite concat_1p.
  exact (rebased jp kq w).
Defined.
End Incidence.
End CDNormalizerPoleIncidences.
