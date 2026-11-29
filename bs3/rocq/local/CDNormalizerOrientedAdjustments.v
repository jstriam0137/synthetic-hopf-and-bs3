(** Boundary markings of the directly read, oriented square. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
From Octonionic Require Import BRDiamondNaturality.
Require CDNormalizerChangedInterchange CDCarrierDoubleRead.
Local Open Scope path_scope.
Module CDNormalizerOrientedAdjustments.
Import CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.
Local Notation mk4:=CDNormalizerAngularSlide.CDNormalizerAngularSlide.marks.
Local Notation ch:=CDNormalizerOuterColumns.CDNormalizerOuterColumns.chain.
Local Notation vm:=CDCarrierDoubleRead.CDCarrierDoubleRead.vmark.
Local Notation invcomp:=CDCarrierDoubleRead.CDCarrierDoubleRead.vertical_chain.
Local Notation orient:=CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.oriented.
Local Notation vt:=map_vertical_cap.
Local Notation ht:=map_horizontal_cap.
Local Definition flip_agrees {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}(p:x=y)
  {u:f x=f y}{v:g(f x)=g(f y)}(a:ap f p=u)(b:ap g u=v):
  CDRelativeSquareMap.CDRelativeSquareMap.flip_joined f g a b=invcomp f g p a b.
Proof. destruct a,b,p. reflexivity. Defined.
Section vertical.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z){x y z:X}(p:x=y)(q:z=y)
  {p' q' p'' q''}(a:ap f p=p')(b:ap f q=q')(i:ap g p'=p'')(j:ap g q'=q'')
  {aa:ap (g o f) p=p''}{bb:ap (g o f) q=q''}
  (alpha:ch f g a i=aa)(beta:ch f g b j=bb).
Let src:=edges p q^ p q^.
Let mid:=edges p' q'^ p' q'^.
Let dst:=edges p'' q''^ p'' q''^.
Let v1:frame (boundary_map f src) mid:=((a,vm f b),(a,vm f b)).
Let v2:frame (boundary_map g mid) dst:=((i,vm g j),(i,vm g j)).
Definition vertical_marks:=mk4 alpha (invcomp f g q b j @ ap (vm (g o f)) beta)
  alpha (invcomp f g q b j @ ap (vm (g o f)) beta).
Definition vertical_change (t:fill src):=
  ap011 (fun l r=>map_oriented_square (g o f) l r l r t) alpha beta.
Definition vertical_reading (t:fill src):
  CDRelativeSquareMap.CDRelativeSquareMap.compose f g a b a b i j i j t @ vertical_change t=
  sequential f g v1 v2 t @ ap (fun marks:frame (boundary_map (g o f) src) dst=>read (g o f) marks t) vertical_marks.
Proof.
  unfold vertical_change,vertical_marks. destruct alpha,beta. cbn [ap ap011].
  rewrite !concat_p1. pose proof (orient f g a b a b i j i j t) as h.
  unfold CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.inverse_edges in h.
  rewrite !(flip_agrees f g) in h. exact h.
Defined.
End vertical.
Section horizontal.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z){x y z:X}(p:x=y)(q:x=z)
  {p' q' p'' q''}(a:ap f p=p')(b:ap f q=q')(i:ap g p'=p'')(j:ap g q'=q'')
  {aa:ap (g o f) p=p''}{bb:ap (g o f) q=q''}
  (alpha:ch f g a i=aa)(beta:ch f g b j=bb).
Let src:=edges p q^ q p^.
Let mid:=edges p' q'^ q' p'^.
Let dst:=edges p'' q''^ q'' p''^.
Let v1:frame (boundary_map f src) mid:=((a,vm f b),(b,vm f a)).
Let v2:frame (boundary_map g mid) dst:=((i,vm g j),(j,vm g i)).
Definition horizontal_marks:=mk4 alpha (invcomp f g q b j @ ap (vm (g o f)) beta)
  beta (invcomp f g p a i @ ap (vm (g o f)) alpha).
Definition horizontal_change (t:fill src):=
  ap011 (fun l r=>map_oriented_square (g o f) l r r l t) alpha beta.
Definition horizontal_reading (t:fill src):
  CDRelativeSquareMap.CDRelativeSquareMap.compose f g a b b a i j j i t @ horizontal_change t=
  sequential f g v1 v2 t @ ap (fun marks:frame (boundary_map (g o f) src) dst=>read (g o f) marks t) horizontal_marks.
Proof.
  unfold horizontal_change,horizontal_marks. destruct alpha,beta. cbn [ap ap011].
  rewrite !concat_p1. pose proof (orient f g a b b a i j j i t) as h.
  unfold CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.inverse_edges in h.
  rewrite !(flip_agrees f g) in h. exact h.
Defined.
End horizontal.
End CDNormalizerOrientedAdjustments.

