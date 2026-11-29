From HoTT Require Import Basics Types Colimits.Pushout Cubical.PathSquare
  Homotopy.Join.Core Homotopy.Suspension.
From Octonionic Require Import BRDiamond BRDiamondNaturality.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDRelativeSquareMap.
Section Map.
Context {X Y Z:Type} (f:X->Y)(g:Y->Z).
Let joined {x y:X}{p:x=y}{u:f x=f y}{v:g(f x)=g(f y)}
  (a:ap f p=u)(b:ap g u=v):ap (g o f) p=v:=
  ap_compose f g p @ ap (ap g) a @ b.
Local Definition flip_joined {x y:X}{p:x=y}{u:f x=f y}{v:g(f x)=g(f y)}
  (a:ap f p=u)(b:ap g u=v):
  joined (ap_V f p @ ap inverse a) (ap_V g u @ ap inverse b)=
    ap_V (g o f) p @ ap inverse (joined a b).
Proof. destruct p,a,b. reflexivity. Defined.
Local Definition raw {x x' y y':X}{p:x=y}{q:x'=y'}{r:x=x'}{s:y=y'}
  {p' q' r' s'}{p'' q'' r'' s''}
  (a:ap f p=p')(b:ap f q=q')(c:ap f r=r')(d:ap f s=s')
  (i:ap g p'=p'')(j:ap g q'=q'')(k:ap g r'=r'')(l:ap g s'=s'')
  (z:PathSquare p q r s):
  sq_GGGG i j k l (sq_ap g (sq_GGGG a b c d (sq_ap f z)))=
    sq_GGGG (joined a i) (joined b j) (joined c k) (joined d l) (sq_ap (g o f) z).
Proof. destruct a,b,c,d,i,j,k,l,z. reflexivity. Defined.
Definition compose {x x' y y':X}{p:x=y}{q:x'=y'}{r:x=y'}{s:x'=y}
  {p' q' r' s'}{p'' q'' r'' s''}
  (a:ap f p=p')(b:ap f q=q')(c:ap f r=r')(d:ap f s=s')
  (i:ap g p'=p'')(j:ap g q'=q'')(k:ap g r'=r'')(l:ap g s'=s'')
  (z:PathSquare p q^ r s^):
  map_oriented_square g i j k l (map_oriented_square f a b c d z)=
  map_oriented_square (g o f) (joined a i) (joined b j) (joined c k) (joined d l) z.
Proof.
  unfold map_oriented_square. refine (raw _ _ _ _ _ _ _ _ z @ _).
  exact (ap011 (fun v w=>sq_GGGG (joined a i) v (joined c k) w (sq_ap (g o f) z))
    (flip_joined b j) (flip_joined d l)).
Defined.
Definition compose_vertical {x x' y:X}{p:x=y}{q:x'=y}{p' q' p'' q''}
  (a:ap f p=p')(b:ap f q=q')(i:ap g p'=p'')(j:ap g q'=q''):
  compose a b a b i j i j (sq_path 1) @ map_vertical_cap (g o f) (joined a i) (joined b j)
  = ap (map_oriented_square g i j i j) (map_vertical_cap f a b) @ map_vertical_cap g i j.
Proof. destruct a,b,i,j,p,q. reflexivity. Defined.
Definition compose_horizontal {x y y':X}{p:x=y}{q:x=y'}{p' q' p'' q''}
  (a:ap f p=p')(b:ap f q=q')(i:ap g p'=p'')(j:ap g q'=q''):
  compose a b b a i j j i (sq_path (concat_pV p @ (concat_pV q)^)) @
    map_horizontal_cap (g o f) (joined a i) (joined b j)
  = ap (map_oriented_square g i j j i) (map_horizontal_cap f a b) @ map_horizontal_cap g i j.
Proof. destruct a,b,i,j,p,q. reflexivity. Defined.
End Map.
Definition sections {A:Type}(P:A->Type)(n s:A)(u:P n)(v:P s):=
  {h:forall i,P i & ((h n=u)*(h s=v))%type}.
Definition fixed_path `{Funext}{A:Type}{P:A->Type}{n s:A}{u:P n}{v:P s}
  (a b:sections P n s u v) (h:forall i,a.1 i=b.1 i)
  (hn:h n @ fst b.2=fst a.2)(hs:h s @ snd b.2=snd a.2):a=b.
Proof.
  destruct a as [a [an as_]], b as [b [bn bs]]; cbn in *.
  assert (eq:forall (d:forall i,P i)(p:a=d)(dn:d n=u)(ds:d s=v),
    apD10 p n @ dn=an -> apD10 p s @ ds=as_ ->
    (a;(an,as_))=(d;(dn,ds)):>sections P n s u v).
  { intros d [] dn ds q r. apply (path_sigma' _ 1),path_prod'.
    - exact (q^ @ concat_1p _).
    - exact (r^ @ concat_1p _). }
  apply (eq b (path_forall _ _ h)); rewrite apD10_path_forall; assumption.
Defined.
Definition act {A:Type}{P Q:A->Type}{n s:A}{u:P n}{v:P s}{u':Q n}{v':Q s}
  (m:forall i,P i->Q i)(en:m n u=u')(es:m s v=v')(a:sections P n s u v):
  sections Q n s u' v':=
  (fun i=>m i (a.1 i);(ap (m n) (fst a.2) @ en,ap (m s) (snd a.2) @ es)).
Section Rectify.
Context `{Funext} {Y:Type}.
Local Notation I:=chamber_interval@{Set}.
Definition edges:={u:((I->Y)*(I->Y))%type & forall k:I*I,(fst u)(fst k)=(snd u)(snd k)}.
Definition panels (e:edges):=
  sections (fun i:I=>PathSquare (e.2(South,North)) (e.2(i,i))^ (e.2(South,i)) (e.2(i,North))^)
    North South (sq_path 1) (sq_path (concat_pV _ @ (concat_pV _)^)).
Let unrec:=@pushout_unrec (I*I) I I Y fst snd.
Definition at_edges (f:Join I I->Y)(e:forall k:I*I,f(joinl(fst k))=f(joinr(snd k)))
  (b:forall k,(unrec f).2 k=e k):panels ((unrec f).1;e):=
  (fun i:I=>map_oriented_square f (b(South,North)) (b(i,i)) (b(South,i)) (b(i,North)) (br_diamond Unit i);
    (map_vertical_cap f (b(South,North)) (b(North,North)),
     map_horizontal_cap f (b(South,North)) (b(South,South)))).
Let native (f:Join I I->Y):panels (unrec f):=at_edges f (unrec f).2 (fun _=>1).
Definition extend (e:edges)(w:hfiber unrec e):panels e:=transport panels w.2 (native w.1).
Let rewrite_panel (f:Join I I->Y)(e:forall k:I*I,f(joinl(fst k))=f(joinr(snd k)))
  (p:(unrec f).2=e):extend ((unrec f).1;e) (f;path_sigma' _ 1 p)=at_edges f e (apD10 p).
Proof. destruct p. reflexivity. Defined.
Definition compute (f:Join I I->Y)(e:forall k:I*I,f(joinl(fst k))=f(joinr(snd k)))
  (b:forall k,(unrec f).2 k=e k):
  extend ((unrec f).1;e) (f;path_sigma' _ 1 (path_forall _ _ b))=at_edges f e b.
Proof. refine (rewrite_panel f e _ @ _). apply (ap (at_edges f e)),path_forall.
  apply apD10_path_forall.
Defined.
Definition unique (e:edges) (u v:hfiber unrec e):extend e u=extend e v:=
  ap (extend e) (@path_contr _ (contr_map_isequiv (equiv_pushout_unrec fst snd Y) e) u v).
End Rectify.
End CDRelativeSquareMap.
