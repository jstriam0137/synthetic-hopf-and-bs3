From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
Require MatchingCocycles TopKernelArithmetic.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module DescendingTopClass.
Section Higher.
Context `{Univalence}{J A B T:Type}(l:J->A)(r:J->B)(u:A->T)(v:B->T)(c:forall j,u(l j)=v(r j))
 (Z:pType).
Local Notation X:=(loops Z).
Local Notation W:=(ChamberSlides.ChamberSlides.weight X).
Local Notation times:=(TopKernelArithmetic.TopKernelArithmetic.times X).
Context (eJ:W->J->X)(eA:W->A->X)(eB:W->B->X)(eT:W->T->X)
 (genA:forall f:A->X,merely {w:W & f=eA w})(genB:forall f:B->X,merely {w:W & f=eB w})
 (inj:forall a b,eJ a=eJ b->merely(a=b))
 (a4:forall w,merely(eA w o l=eJ(times 4 w)))(b3:forall w,merely(eB w o r=eJ(times 3 w)))
 (ta3:forall w,merely(eT w o u=eA(times 3 w)))(tb4:forall w,merely(eT w o v=eB(times 4 w))).
Definition legs (k:Pushout l r->X):merely {w:W &
 ((forall x,k(pushl x)=eT w (u x))*(forall y,k(pushr y)=eT w (v y)))%type}.
Proof.
 pose proof(genA (k o pushl)) as a. pose proof(genB(k o pushr)) as b. strip_truncations.
 destruct a as [a ha],b as [b hb]. pose proof(a4 a) as sa. pose proof(b3 b) as sb. strip_truncations.
 assert(eb:eJ(times 4 a)=eJ(times 3 b)).
 { apply path_forall;intro j. exact((apD10 sa j)^ @ (apD10 ha(l j))^ @ ap k(pglue j) @ apD10 hb(r j) @ apD10 sb j). }
 pose proof(inj _ _ eb) as eq0. strip_truncations. destruct(TopKernelArithmetic.TopKernelArithmetic.kernel X a b eq0) as [w [pa pb]].
 pose proof(ta3 w) as av. pose proof(tb4 w) as bv. strip_truncations. apply tr. exists w. split.
 - intro x. exact(apD10 ha x @ ap (fun z=>eA z x) pa^ @ (apD10 av x)^).
 - intro y. exact(apD10 hb y @ ap (fun z=>eB z y) pb^ @ (apD10 bv y)^).
Defined.
Definition extend (s:forall t:J->loops X,merely {h:B->loops X & forall j,h(r j)=t j})
 (k:Pushout l r->X):merely {f:T->X & k=f o Pushout_rec T u v c}.
Proof.
 pose proof (legs k) as t. strip_truncations. destruct t as [w [a b]].
 pose proof (MatchingCocycles.MatchingCocycles.comparison l r u v c Z k (eT w) a b s) as h.
 strip_truncations. exact(tr(eT w;h)).
Defined.
End Higher.
End DescendingTopClass.
