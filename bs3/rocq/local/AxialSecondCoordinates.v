From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require CohomologyClassGroup SecondOrbitExactness.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module AxialSecondCoordinates.
Module G:=CohomologyClassGroup.CohomologyClassGroup.
Module S:=SecondOrbitExactness.SecondOrbitExactness.
Definition parameters `{Funext}{P Q A B K:Type}{Z:P*Q->K}(f:A->P)(g:B->Q)
 (sf:forall p,merely(hfiber f p))(sg:forall q,merely(hfiber g q))
 (h:forall k,merely{p:A*B & Z(f(fst p),g(snd p))=k})
 (detect:forall a b:A*B,Z(f(fst a),g(snd a))=Z(f(fst b),g(snd b))->a=b)
 (hp:IsHSet P)(hq:IsHSet Q)(hk:IsHSet K):IsEquiv Z.
Proof.
 assert(inj:forall x y:P*Q,Z x=Z y->x=y).
 { intros [x y] [v w] e. pose proof(sf x) as a. pose proof(sf v) as b. pose proof(sg y) as c. pose proof(sg w) as d.
   strip_truncations. destruct a as [a x0],b as [b v0],c as [c y0],d as [d w0].
   destruct x0,v0,y0,w0. exact(ap (fun p:A*B=>(f(fst p),g(snd p))) (detect (a,c)(b,d) e)). }
 apply isequiv_surj_emb. 2: exact(isembedding_isinj_hset Z inj).
 intro k. refine(contr_inhabited_hprop (merely(hfiber Z k)) _).
 refine(Trunc_functor (-1) _ (h k)). intros [[a b] eq]. exact((f a,g b);eq).
Defined.
Section Geometry.
Context `{Univalence}{J U V L T:Type}(u:J->U)(v:J->V).
Let E:=Pushout u v. Let first:=pushl' u v.
Context (l:E->L)(r:E->T)(A:AbGroup).
Let cohom (X:Type):=G.second X A.
Let lu:=G.pull(l o first) K(A,3). Let ru:=G.pull(r o first) K(A,3).
Definition axial (p:cohom L*cohom T):cohom U:=inv(lu(fst p))*ru(snd p).
Definition axis_value (p:cohom L*cohom T):fst((S.restriction u v l r K(A,3) p).1)=axial p.
Proof. destruct p as [a b]. strip_truncations. reflexivity. Defined.
Definition compatible_equal (inj:forall x y:cohom V,G.pull v K(A,3) x=G.pull v K(A,3) y->x=y)
 (s t:S.compatible u v (loops K(A,3)))(e:fst s.1=fst t.1):s=t.
Proof.
 apply path_sigma_hprop,path_prod. 1: exact e.
 apply inj. exact(s.2^ @ ap (G.pull u K(A,3)) e @ t.2).
Defined.
Definition exact_from_axis (inj:forall x y:cohom V,G.pull v K(A,3) x=G.pull v K(A,3) y->x=y)
 (full:IsEquiv axial):S.exact_at u v l r K(A,3).
Proof.
 pose(e:=Build_Equiv _ _ axial full).
 refine(isequiv_adjointify _ (fun w=>e^-1(fst w.1)) _ _).
 - intro w. apply(compatible_equal inj). exact(axis_value _ @ eisretr e _).
 - intro p. exact(ap e^-1 (axis_value p) @ eissect e p).
Defined.
Definition exact_from_parameters {P Q:Type}(f:P->cohom L)(g:Q->cohom T)
 (sf:forall p,merely(hfiber f p))(sg:forall q,merely(hfiber g q))
 (generation:forall k:cohom U,merely{p:P*Q & axial(f(fst p),g(snd p))=k})
 (detection:forall a b:P*Q,axial(f(fst a),g(snd a))=axial(f(fst b),g(snd b))->a=b)
 (diagonal:forall x y:cohom V,G.pull v K(A,3) x=G.pull v K(A,3) y->x=y):
 S.exact_at u v l r K(A,3):=
 exact_from_axis diagonal (parameters f g sf sg generation detection _ _ _).
End Geometry.
End AxialSecondCoordinates.
