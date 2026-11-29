From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitCohomology.
Require LowerOrbitTests MatchingCocycles.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module SecondOrbitExactness.
Module C:=LowerOrbitTests.LowerOrbitTests.
Local Notation classes:=C.classes.
Local Notation pull:=C.pull.
Definition represented {X Y:Type}(a:classes X Y):merely{f:X->Y & a=tr f}.
Proof. revert a. simple refine(Trunc_ind _ _). intro f. exact(tr(f;1)). Defined.
Section Diagram.
Context `{Univalence}{J U V L T:Type}(u:J->U)(v:J->V).
Let E:=Pushout u v. Let left:=pushl' u v. Let right:=pushr' u v.
Context (l:E->L)(r:E->T).
Definition compatible (Y:Type):={p:classes U Y * classes V Y & pull u (fst p)=pull v(snd p)}.
Definition restrict_class {Y:Type}(c:classes E Y):compatible Y.
Proof. revert c. simple refine (Trunc_rec _). intro f. exists (tr(f o left),tr(f o right)).
 change (@tr 0 _ (f o left o u)=tr(f o right o v)). apply ap,path_forall. intro x. exact(ap f (pglue x)).
Defined.
Definition diff (Z:pType)(p:classes L (loops Z)*classes T (loops Z)):classes E (loops Z):=
 @Trunc_rec 0 _ _ _ (fun f:L->loops Z=>Trunc_rec (fun g:T->loops Z=>tr(fun e=>(f(l e))^ @ g(r e))) (snd p)) (fst p).
Definition restriction (Z:pType)(p:classes L (loops Z)*classes T (loops Z)):compatible (loops Z):=
 restrict_class (diff Z p).
Definition exact_at (Z:pType):=IsEquiv(restriction Z).
Definition kernel (Z:pType)(exactness:exact_at Z):C.class_kernel u v l r (loops Z).
Proof.
 intros a b. revert b. revert a. simple refine (Trunc_ind _ _). intro f. simple refine(Trunc_ind _ _). intro g. intros eU eV.
 pose proof((equiv_path_Tr (n:=-1) (f o l o left)(g o r o left))^-1 eU) as hU.
 pose proof((equiv_path_Tr (n:=-1) (f o l o right)(g o r o right))^-1 eV) as hV. strip_truncations.
 assert(q:restriction Z (tr f,tr g)=restriction Z (C.zero (loops Z),C.zero (loops Z))).
 { apply path_sigma_hprop,path_prod.
   - change (@tr 0 _ (fun s:U=>(f(l(left s)))^ @ g(r(left s)))=tr(fun _:U=>point(loops Z))). apply ap,path_forall. intro s. exact(whiskerR (ap inverse (apD10 hU s)) _ @ concat_Vp _).
   - change (@tr 0 _ (fun t:V=>(f(l(right t)))^ @ g(r(right t)))=tr(fun _:V=>point(loops Z))). apply ap,path_forall. intro t. exact(whiskerR (ap inverse (apD10 hV t)) _ @ concat_Vp _). }
 pose(p:=equiv_inj (Build_Equiv _ _ _ exactness) q). exact(ap fst p,ap snd p).
Defined.
Local Definition compare (Z:pType)(k h:E->loops Z)(a:k o left==h o left)(b:k o right==h o right)
 (fixup:forall g:J->loops(loops Z),merely{f:V->loops(loops Z) & forall x,f(v x)=g x}):merely(k==h).
Proof.
 pose(eqv:=fun j:J=>ap idmap(pglue' u v j)).
 pose proof(MatchingCocycles.MatchingCocycles.comparison u v left right eqv Z k h a b fixup) as e.
 strip_truncations. apply tr. intro x. exact(apD10 e x @ ap h(pushout_rec_unrec u v _ idmap x)).
Defined.
Definition onto (Z:pType)(exactness:exact_at Z)
 (fixup:forall g:J->loops(loops Z),merely{f:V->loops(loops Z) & forall x,f(v x)=g x})(k:E->loops Z):
 merely {s:L->loops Z & {g:T->loops Z & forall e,k e=(s(l e))^ @ g(r e)}}.
Proof.
 pose(chart:=Build_Equiv _ _ (restriction Z) exactness). pose(init:=restrict_class (tr k)).
 pose(p:=chart^-1 init). pose proof(represented(fst p)) as f. pose proof(represented(snd p)) as g.
 strip_truncations. destruct f as [f hf],g as [g hg].
 assert(p0:p=(tr f,tr g)). { apply path_prod;assumption. }
 pose(h:=(ap chart p0)^ @ eisretr chart init).
 pose(t:=fun e:E=>(f(l e))^ @ g(r e)).
 pose proof ((equiv_path_Tr (n:=-1) (t o left)(k o left))^-1 (ap (fun c:compatible(loops Z)=>fst c.1) h)) as a.
 pose proof ((equiv_path_Tr (n:=-1) (t o right)(k o right))^-1 (ap (fun c:compatible(loops Z)=>snd c.1) h)) as b.
 strip_truncations. pose proof(compare Z k t (apD10 a^)(apD10 b^) fixup) as kt.
 strip_truncations. apply tr. exists f,g. exact kt.
Defined.
Definition transport_null {X Y:Type}(e:X<~>Y)(base:E)(q:null_overlap_restrictions l r base Y):
 null_overlap_restrictions l r base X.
Proof. intros f g k. strip_truncations.
 pose proof(q (e o f)(e o g)(tr(fun t=>ap e(k t)))) as y. strip_truncations.
 exact(tr((fun x=>equiv_inj e (fst y x)),(fun t=>equiv_inj e(snd y t)))).
Defined.
Definition null_second (base:E)(A:AbGroup)(exactness:exact_at K(A,3)):null_overlap_restrictions l r base K(A,2):=
 transport_null (pointed_equiv_equiv(pequiv_loops_em_em A 2)) base
 (C.null_legs u v l r base (loops K(A,3))(kernel K(A,3) exactness)).
Definition third_difference (A:AbGroup)(exactness:exact_at K(A,3))
 (fixup:forall k:J->loops(loops K(A,3)),merely{h:V->loops(loops K(A,3)) & forall j,h(v j)=k j}):
 loop_restrictions_surject l r K(A,3).
Proof.
 intro z. pose proof(@merely_path_is0connected _ K(A,3) (is0connected_em 2) (point K(A,3)) z) as p.
 strip_truncations. destruct p. exact(onto K(A,3) exactness fixup).
Defined.
End Diagram.
End SecondOrbitExactness.
