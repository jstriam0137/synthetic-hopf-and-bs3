(** Identify the composite chart with the directly marked chart. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDNormalizerSquareInterchange CDNormalizerAngularSlide CDRelativeSquareMap CDCarrierDoubleRead.
Local Open Scope path_scope.
Module CDNormalizerChangedInterchange.
Import CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.
Local Notation marks:=CDNormalizerAngularSlide.CDNormalizerAngularSlide.marks.
Definition change_face {T V:Type}(f:T->V){a b c d:T}{s s':boundary a b c d}{t t'}
  (u:frame s s')(v:frame t t'){i i0:frame (boundary_map f s) t}{j j0:frame (boundary_map f s') t'}
  (p:i=i0)(q:j=j0)(h:face f u v i j):face f u v i0 j0.
Proof. destruct p,q. exact h. Defined.
Definition computed {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{s s':boundary a b c d}{t t' y y'}
  (u:frame s s')(v:frame t t')(w:frame y y')
  (i:frame (boundary_map f s) t)(i':frame (boundary_map f s') t')
  (j:frame (boundary_map g t) y)(j':frame (boundary_map g t') y')
  (h:face f u v i i')(k:face g v w j j')
  {direct:frame (boundary_map (g o f) s) y}{direct':frame (boundary_map (g o f) s') y'}
  (p:chain f g i j=direct)(q:chain f g i' j'=direct')
  (h0:face (g o f) u w direct direct')
  (calibrated:change_face (g o f) u w p q (compose_face f g u v w i i' j j' h k)=h0)(z:fill s):
  (ap (read g j') (slide f u v i i' h z) @ slide g v w j j' k (read f i z)) @
    ap (rebase w) (sequential f g i j z @ ap (fun m=>read (g o f) m z) p)=
    (sequential f g i' j' (rebase u z) @ ap (fun m=>read (g o f) m (rebase u z)) q) @
    slide (g o f) u w direct direct' h0 z.
Proof. destruct p,q,calibrated. cbn [ap]. rewrite !concat_p1. apply interchange. Defined.
Section Free.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z){x x' y y':X}{p:x=y}{q:x'=y'}{r:x=x'}{s:y=y'}
  {p' q' r' s'}{p'' q'' r'' s''}
  (a:ap f p=p')(b:ap f q=q')(c:ap f r=r')(d:ap f s=s')
  (i:ap g p'=p'')(j:ap g q'=q'')(k:ap g r'=r'')(l:ap g s'=s'').
Let orig:=edges p q r s. Let middle:=edges p' q' r' s'. Let last:=edges p'' q'' r'' s''.
Definition ordinary (z:PathSquare p q r s):
  CDRelativeSquareMap.CDRelativeSquareMap.raw f g a b c d i j k l z=
    @sequential X Y Z f g _ _ _ _ orig middle last ((a,b),(c,d)) ((i,j),(k,l)) z.
Proof. unfold orig,middle,last. destruct a,b,c,d,i,j,k,l,z. reflexivity. Defined.
End Free.
Local Definition relabel {T:Type}{w x y z:T}{p:w=x}{q:y=z}{r:w=y}{s:x=z}{p' q' r' s'}
  (a0:p=p'){b0 b1:q=q'}(c0:r=r'){d0 d1:s=s'}(ub:b0=b1)(ud:d0=d1)(cell:PathSquare p q r s):
  ap011 (fun v w=>sq_GGGG a0 v c0 w cell) ub ud=
    ap (fun m:frame (edges p q r s) (edges p' q' r' s')=>rebase m cell) (marks 1 ub 1 ud).
Proof. destruct ub,ud. reflexivity. Defined.
Section Oriented.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z){x x' y y':X}{p:x=y}{q:x'=y'}{r:x=y'}{s:x'=y}
  {p' q' r' s'}{p'' q'' r'' s''}
  (a:ap f p=p')(b:ap f q=q')(c:ap f r=r')(d:ap f s=s')
  (i:ap g p'=p'')(j:ap g q'=q'')(k:ap g r'=r'')(l:ap g s'=s'').
Local Notation vm:=CDCarrierDoubleRead.CDCarrierDoubleRead.vmark.
Local Notation ch:=CDNormalizerOuterColumns.CDNormalizerOuterColumns.chain.
Let src:=edges p q^ r s^. Let mid:=edges p' q'^ r' s'^. Let dst:=edges p'' q''^ r'' s''^.
Let first:frame (boundary_map f src) mid:=((a,vm f b),(c,vm f d)).
Let second:frame (boundary_map g mid) dst:=((i,vm g j),(k,vm g l)).
Let last:frame (boundary_map (g o f) src) dst:=
  ((ch f g a i,vm (g o f) (ch f g b j)),(ch f g c k,vm (g o f) (ch f g d l))).
Definition inverse_edges:chain f g first second=last:=
  marks 1 (CDRelativeSquareMap.CDRelativeSquareMap.flip_joined f g b j)
    1 (CDRelativeSquareMap.CDRelativeSquareMap.flip_joined f g d l).
Definition oriented (z:fill src):
  CDRelativeSquareMap.CDRelativeSquareMap.compose f g a b c d i j k l z=
    sequential f g first second z @ ap (fun m=>read (g o f) m z) inverse_edges.
Proof.
  unfold CDRelativeSquareMap.CDRelativeSquareMap.compose. refine (concat2 _ _).
  - apply ordinary.
  - apply relabel.
Defined.
End Oriented.
End CDNormalizerChangedInterchange.
