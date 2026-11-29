From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitDimension OrbitCohomology.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module SmallCohomologyContraction.
Section Tests.
Context `{Univalence} {O L W:Type}(l:O->L)(r:O->W)(a:O).
Let X:=Pushout l r.
Let x:X:=pushl' l r (l a).
Context (small:IsSmall@{Set _} X).
Let S:Set:=@smalltype _ small.
Let e:S<~>X:=@equiv_smalltype _ small.
Let Y:pType@{Set}:=[S,e^-1 x].
Definition vanishes (n:nat)(v:pushout_cohomology_test l r a n):reduced_classes_vanish n Y.
Proof.
 intros A f. pose (h:=vanishing_on_pushout l r a n v A (f o e^-1)).
 refine (Trunc_functor (-1) _ h). intros h0 b. exact (h0(e b) @ ap f (eissect e b)).
Defined.
Definition contraction (d:dimension_at_most@{_ Set _} 5 X)(sc:IsConnected (Tr 1) X)
 (v2:pushout_cohomology_test l r a 2)(v3:pushout_cohomology_test l r a 3)
 (v4:pushout_cohomology_test l r a 4)(v5:pushout_cohomology_test l r a 5):Contr X.
Proof.
 refine (@contr_equiv' _ _ e _). apply (finite_cohomology_contraction Y).
 - intros P c. refine (Trunc_functor (-1) _ (d (fun z=>P(e^-1 z)) (fun z=>c _))).
   intros s b. exact (transport P (eissect e b) (s(e b))).
 - exact (@isconnected_equiv' (Tr 1) _ _ e^-1%equiv sc).
 - exact (vanishes 2 v2).
 - exact (vanishes 3 v3).
 - exact (vanishes 4 v4).
 - exact (vanishes 5 v5).
Defined.
End Tests.
End SmallCohomologyContraction.
