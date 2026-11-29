(** Reversing a pair of equatorial edges before and after their two
    successive chart changes gives the same marked reversal. *)
From HoTT Require Import Basics Types.
Require CDCarrierDoubleRead CDCarrierEdgePasting CDNormalizerPoleChart CDNormalizerCarrierAngles.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerFlipPasting.
Local Notation chain:=CDNormalizerOuterColumns.CDNormalizerOuterColumns.chain.
Local Notation rev:=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair.
Local Notation rawpair:=CDNormalizerColumnSquare.CDNormalizerColumnSquare.pair_mark.
Local Notation pairing:=CDJoinedCorrection.CDJoinedCorrection.pair_path.
Definition adjust {T V:Type}(g:T->V){x y z:T}(p:x=z)(q:y=z)
  {r:g x=g z}{s:g y=g z}(u:ap g p@1=r)(v:ap g q@1=s)
  {u':ap g p=r}{v':ap g q=s}
  (a:(concat_p1 _)^ @u=u')(b:(concat_p1 _)^ @v=v'):
  rawpair g 1 p q u v=CDCarrierDoubleRead.CDCarrierDoubleRead.pair g u' v':=
  ap (fun d=>pairing g p q @ d) (ap011 (fun m n=>ap011 (fun j k=>j@k^) m n) a b).
Definition axis {X T V:Type}(f:X->T)(g:T->V){x y z:X}(p:x=z)(q:y=z)
  {p0:f x=f z}{q0:f y=f z}{p1:g(f x)=g(f z)}{q1:g(f y)=g(f z)}
  (l:ap f p=p0)(r:ap f q=q0)(u:ap g p0@1=p1)(v:ap g q0@1=q1)
  {u':ap g p0=p1}{v':ap g q0=q1}{u'':ap (g o f) p=p1}{v'':ap (g o f) q=q1}
  (a:(concat_p1 _)^ @u=u')(b:(concat_p1 _)^ @v=v')
  (c:chain f g l u'=u'')(d:chain f g r v'=v''):
  chain f g (CDCarrierDoubleRead.CDCarrierDoubleRead.pair f l r) (rawpair g 1 p0 q0 u v)=CDCarrierDoubleRead.CDCarrierDoubleRead.pair (g o f) u'' v'':=
  (ap (chain f g (CDCarrierDoubleRead.CDCarrierDoubleRead.pair f l r)) (adjust g p0 q0 u v a b) @ CDCarrierDoubleRead.CDCarrierDoubleRead.pair_chain f g p q l r u' v') @
   ap011 (CDCarrierDoubleRead.CDCarrierDoubleRead.pair (g o f)) c d.
Section Flip.
Context {X T V:Type}(f:X->T)(g:T->V){x y z:X}(p:x=z)(q:y=z)
  {p0:f x=f z}{q0:f y=f z}{p1:g(f x)=g(f z)}{q1:g(f y)=g(f z)}
  (l:ap f p=p0)(r:ap f q=q0)(u:ap g p0@1=p1)(v:ap g q0@1=q1)
  {u':ap g p0=p1}{v':ap g q0=q1}{u'':ap (g o f) p=p1}{v'':ap (g o f) q=q1}
  (a:(concat_p1 _)^ @u=u')(b:(concat_p1 _)^ @v=v')
  (c:chain f g l u'=u'')(d:chain f g r v'=v'').
Let right:=CDCarrierDoubleRead.CDCarrierDoubleRead.vertical_chain f g (p@q^) (CDCarrierDoubleRead.CDCarrierDoubleRead.pair f l r) (rawpair g 1 p0 q0 u v) @
  ap (CDCarrierDoubleRead.CDCarrierDoubleRead.vmark (g o f)) (axis f g p q l r u v a b c d).
Let left:=axis f g q p r l v u b a d c.
Let joined:=CDCarrierEdgePasting.CDCarrierEdgePasting.paste f g (rev p q)
  (CDCarrierDoubleRead.CDCarrierDoubleRead.pair f r l) (CDCarrierDoubleRead.CDCarrierDoubleRead.vmark f (CDCarrierDoubleRead.CDCarrierDoubleRead.pair f l r)) (rawpair g 1 q0 p0 v u)
  (CDCarrierDoubleRead.CDCarrierDoubleRead.vmark g (rawpair g 1 p0 q0 u v)) (rev p0 q0) (rev p1 q1)
  (CDNormalizerPoleChart.CDNormalizerPoleChart.swap f p q l r) (CDNormalizerCarrierAngles.CDNormalizerCarrierAngles.exchange g 1 p0 q0 u v).
Definition turn:
  (whiskerL _ right)^ @ joined @ whiskerR left _ = CDNormalizerPoleChart.CDNormalizerPoleChart.swap (g o f) p q u'' v''.
Proof.
  unfold joined,left,right. destruct a,b,c,d,u,v,l,r,p,q. reflexivity.
Defined.
End Flip.
End CDNormalizerFlipPasting.
