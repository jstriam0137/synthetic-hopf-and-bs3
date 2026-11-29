(** The unchanged edge and the terminal identity transports at a pole. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDNormalizerAngularSlide CDCarrierFaceInversion.
Local Open Scope path_scope.
Module CDNormalizerUnitFaces.
Import CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.
Local Notation align:=CDCarrierFaceInversion.CDCarrierFaceInversion.align.
Local Notation edge:=CDCarrierEdgePasting.CDCarrierEdgePasting.edge.
Definition idle {T:Type}{a b:T}(p:a=b):1@p=p@1:=concat_1p p @ (concat_p1 p)^.
Definition unchanged {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}(p:x=y)
  {q:f x=f y}{r:g(f x)=g(f y)}(a:ap f p=q)(b:ap g q=r)
  (direct:ap (g o f) p=r)(law:edge f g a b=direct):
  align f g (idpath p) a a b b direct direct law law 1 1 (idle a) (idle b)=idle direct.
Proof. destruct law,a,b,p. reflexivity. Defined.
Definition trim {T:Type}{x y z:T}(p:x=y)(q:y=z):((p@1)@q)@1=p@q:=
  concat_p1 _ @ whiskerR (concat_p1 p) q.
Definition extend {T:Type}{x y z:T}(p:x=y)(q:y=z){r:x=z}(h:r=p@q):r=((p@1)@q)@1.
Proof. rewrite !concat_p1. exact h. Defined.
Definition recovers {T:Type}{x y z:T}(p:x=y)(q:y=z){r:x=z}(h:r=p@q):
  extend p q h @ trim p q=h.
Proof. revert r h. refine (paths_ind_r _ _ _). destruct p,q. reflexivity. Defined.
Definition shift {X Y:Type}(f:X->Y){a b c d:X}{s s':boundary a b c d}{t t'}
  {u u':frame s s'}(v:frame t t')(i:frame (boundary_map f s) t)(j:frame (boundary_map f s') t')
  (e:u=u')(h:face f u' v i j)(z:fill s):
  ap (read f j) (ap (fun m=>rebase m z) e) @ slide f u' v i j h z=
    slide f u v i j (transport (fun m=>face f m v i j) e^ h) z.
Proof. destruct e. apply concat_1p. Defined.
End CDNormalizerUnitFaces.
