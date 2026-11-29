(** The componentwise pasting of a marked square agrees with the
    pasting of the same paths used by the equatorial chart. *)
From HoTT Require Import Basics Types.
Require CDNormalizerAngularSlide CDCarrierEdgePasting.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerScalarPasting.
Module E:=CDCarrierEdgePasting.CDCarrierEdgePasting.
Module I:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.
Definition compares {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}{p q:x=y}(h:p=q)
 {p' q':f x=f y}{p'' q'':g(f x)=g(f y)}
 (l:ap f p=p')(r:ap f q=q')(l':ap g p'=p'')(r':ap g q'=q'')(h':p'=q')(h'':p''=q'')
 (a:ap (ap f) h @ r=l@h')(b:ap (ap g) h' @ r'=l'@h''):
 I.scalar (ap f) (ap g) (ap (g o f)) (ap_compose f g) h h' h'' l r l' r' a b =
 E.paste f g h l r l' r' h' h'' a b.
Proof.
  destruct h,h',h'',l,l'. cbn [ap] in a,b.
  revert r a r' b. srapply CDNormalizerAngularSlide.CDNormalizerAngularSlide.just_unit.
  srapply CDNormalizerAngularSlide.CDNormalizerAngularSlide.just_unit.
  destruct p. reflexivity.
Defined.
End CDNormalizerScalarPasting.
