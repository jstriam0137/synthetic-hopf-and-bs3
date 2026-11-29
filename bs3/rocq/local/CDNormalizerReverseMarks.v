From HoTT Require Import Basics Types Homotopy.Join.
Require CDNormalizerCentralRectangle CDNormalizerAxisMarks CDJoinedCorrection CDEulerExteriorCalculus.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerReverseMarks.
Import CDNormalizerAxisMarks.CDNormalizerAxisMarks.
Import CDEulerExteriorCalculus.CDEulerExteriorCalculus.
Local Definition rev {X Y:Type}(f:X->Y){x y:X}(p:x=y){q:f x=f y}(a:ap f p=q):=
  ap_V f p @ ap inverse a.
Definition normalized_reverse {X Y:Type}(f:X->Y){x y z:X}(p:x=z)(q:y=z)
  {p':f x=f z}{q':f y=f z}(a:ap f p=p')(b:ap f q=q'):
  (CDJoinedCorrection.CDJoinedCorrection.pair_path f q p @ (b @@ ap inverse a)) @ reverse q' p'=
  ap (ap f) (reverse q p) @ rev f (p@q^) (CDJoinedCorrection.CDJoinedCorrection.pair_path f p q @ (a @@ ap inverse b)).
Proof. destruct a,b,p,q. reflexivity. Defined.
Definition reversed_chain {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}(p:x=y)
  {q:f x=f y}{r:g(f x)=g(f y)}(a:ap f p=q)(b:ap g q=r):
  chain f g p^ (rev f p a) (rev g q b)=rev (g o f) p (chain f g p a b).
Proof. destruct a,b,p. reflexivity. Defined.
Definition reverse_chart {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}(p:x=y)
  {q:f x=f y}{r:g(f x)=g(f y)}(a:ap f p=q)(b:ap g q=r)
  {m:y=x}(mrev:m=p^){n:f y=f x}(nrev:n=q^)(mn:ap f m = n)
  (mark:mn @ nrev=ap (ap f) mrev @ rev f p a):
  chain f g m mn (ap (ap g) nrev @ rev g q b) =
    ap (ap (g o f)) mrev @ rev (g o f) p (chain f g p a b).
Proof.
  revert mn mark. revert n nrev. refine (paths_ind_r _ _ _).
  revert m mrev. refine (paths_ind_r _ _ _).
  intros mn mark. rewrite concat_p1,concat_1p in mark. destruct mark^.
  rewrite !concat_1p. apply reversed_chain.
Defined.
Definition partial {X Y Z W:Type}(f:X->Y)(g:Y->Z)(j:Z->W){x y:X}(p:x=y)
  {q:f x=f y}{r r':g(f x)=g(f y)}{w:j(g(f x))=j(g(f y))}
  (a:ap f p=q)(b:ap g q=r)(e:r=r')(v:ap j r'=w):
  (CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.axis f j p q a g @ ap (ap j) (b@e)) @ v=
  chain (g o f) j p (chain f g p a b) (ap (ap j) e @ v).
Proof. destruct a,b,e,v,p. reflexivity. Defined.
Definition append_reverse {X Y:Type}(j:X->Y){x y:X}(p:x=y){w s t:j x=j y}
  (a:ap j p=w)(b:w=s)(c:s=t):
  (ap_V j p @ ap inverse ((a@b)@c))=rev j p a @ ap inverse (b@c).
Proof. destruct a,b,c,p. reflexivity. Defined.
Definition negative_calc {X Y Z U V:Type}(f:X->Y)(g:Y->Z)(t:Z->U)(j:U->V)
  {x y:X}(p:x=y){q:f x=f y}{r:g(f x)=g(f y)}{s:g(f y)=g(f x)}
  {v:t(g(f x))=t(g(f y))}{w:t(g(f y))=t(g(f x))}
  {a0 a1 a2:j(t(g(f y)))=j(t(g(f x)))}
  (a:ap f p=q)(b:ap g q=r)(e:r=s^)(c:ap t r=v)(d:ap t s=w)(ee:v=w^)
  (hc:c@ee=ap (ap t) e @ rev t s d)(h:ap j w=a0)(i:a0=a1)(k:a1=a2):
  (CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.axis f (j o t) p q a g @
    ap (ap (j o t)) (b@e)) @ (ap_V (j o t) s @ ap inverse ((chain t j s d h @ i) @ k))=
  (ap_compose (t o (g o f)) j p @ (ap (ap j) (chain (g o f) t p (chain f g p a b) c) @
    ((ap (ap j) ee @ ap_V j w) @ ap inverse h))) @ ap inverse (i @ k).
Proof.
  rewrite (append_reverse (j o t) s (chain t j s d h) i k),concat_p_pp. apply whiskerR.
  refine (partial f g (j o t) p a b e _ @ _).
  rewrite <- (reverse_chart t j s d h e ee c hc).
  refine ((nest (g o f) t j p (chain f g p a b) c (ap (ap j) ee @ rev j w h))^ @ _).
  unfold rev. rewrite (concat_pp_p (ap (ap j) ee) (ap_V j w) (ap inverse h)).
  apply concat_pp_p.
Defined.
End CDNormalizerReverseMarks.
