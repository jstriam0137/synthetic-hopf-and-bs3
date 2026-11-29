From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
From HoTT.WildCat Require Import Core Equiv.
Require LowerOrbitTests.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CohomologyClassGroup.
Local Notation cls:=LowerOrbitTests.LowerOrbitTests.classes.
Section Loops.
Context `{Univalence}(X:Type)(Z:pType).
Let Hc:=cls X (loops Z).
Definition mul (a b:Hc):Hc:=Trunc_rec (fun f:X->loops Z=>Trunc_rec (fun g:X->loops Z=>tr(fun x=>f x @ g x)) b) a.
Definition negate:Hc->Hc:=Trunc_functor 0 (fun f:X->loops Z=>fun x=>(f x)^).
Definition group:Group.
Proof.
 refine(Build_Group Hc mul (tr(const(point(loops Z)))) negate _). repeat split.
 - exact _.
 - intros a b c. strip_truncations. apply (ap tr),path_forall. intro x. apply concat_p_pp.
 - intro a. strip_truncations. apply (ap tr),path_forall. intro x. apply concat_1p.
 - intro a. strip_truncations. apply (ap tr),path_forall. intro x. apply concat_p1.
 - intro a. strip_truncations. apply (ap tr),path_forall. intro x. apply concat_Vp.
 - intro a. strip_truncations. apply (ap tr),path_forall. intro x. apply concat_pV.
Defined.
End Loops.
Definition pull `{Univalence}{X Y:Type}(p:X->Y)(Z:pType):GroupHomomorphism (group Y Z)(group X Z).
Proof. snapply (@Build_GroupHomomorphism (group Y Z) (group X Z) (LowerOrbitTests.LowerOrbitTests.pull p)).
 intros a b. strip_truncations. reflexivity. Defined.
Local Definition action {Z Y:pType}(f:Z->*Y):loops Z->*loops Y:=fmap loops f.
Definition target `{Univalence}(X:Type){Z Y:pType}(f:Z->*Y):GroupHomomorphism(group X Z)(group X Y).
Proof. snapply (@Build_GroupHomomorphism (group X Z) (group X Y) (@Trunc_functor 0 (X->loops Z)(X->loops Y) (fun g:X->loops Z=>fun x=>action f (g x)))).
 intros a b. strip_truncations. apply (ap tr),path_forall. intro x. apply fmap_loops_pp. Defined.
Definition target_equiv `{Univalence}(X:Type){Z Y:pType}(e:Z<~>*Y):IsEquiv(target X e).
Proof.
 pose(k:=pointed_equiv_equiv (emap loops e)).
 exact(equiv_isequiv (equiv_O_functor (Tr 0) (equiv_postcompose' (A:=X) k))).
Defined.
Definition commutes `{Univalence}(X:Type)(A:AbGroup):Commutative (A:=group X K(A,3)) sg_op.
Proof.
 pose(e:=pequiv_loops_em_em A 3). pose(h:=target X e).
 pose(he:=Build_Equiv _ _ h (target_equiv X e)).
 intros a b. apply(equiv_inj he).
 refine(grp_homo_op h a b @ _ @ (grp_homo_op h b a)^).
 generalize(h a)(h b). intros c d. strip_truncations. apply (ap tr),path_forall.
 intro x. apply eckmann_hilton.
Defined.
Definition second `{Univalence}(X:Type)(A:AbGroup):AbGroup:=Build_AbGroup (group X K(A,3)) (commutes X A).
End CohomologyClassGroup.
