From HoTT Require Import Basics Types Pointed HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
Require CohomologyClassGroup ClassRestrictionTransfer.
Local Open Scope path_scope.
Local Open Scope mc_mult_scope.
Module SmallClassTransfer.
Module C:=CohomologyClassGroup.CohomologyClassGroup.
Module R:=ClassRestrictionTransfer.ClassRestrictionTransfer.
Definition inverse_square {X Y XS YS:Type}(e:XS<~>X)(k:YS<~>Y)(f:X->Y)(s:XS->YS)
 (h:forall x,k(s x)=f(e x))(x:X):k^-1 (f x)=s(e^-1 x).
Proof. apply(equiv_inj k). exact(eisretr k _ @ (ap f (eisretr e x))^ @ (h _)^). Defined.
Section Cochains.
Universe u w.
Context `{Univalence}{X:Type@{u}}{XS:Set}(e:XS<~>X)(Z:pType@{Set}).
Let SX:=C.group@{Set Set Set Set} XS Z. Let LX:=C.group@{u Set w w} X Z.
Let lift:GroupHomomorphism SX LX:=C.pull e^-1 Z.
Let read:GroupHomomorphism LX SX:=C.pull e Z.
Definition lift_equiv:IsEquiv lift.
Proof.
 refine(isequiv_adjointify _ read _ _).
 - intro a. strip_truncations. apply(ap tr),path_forall. intro x. exact(ap a (eisretr e x)).
 - intro a. strip_truncations. apply(ap tr),path_forall. intro x. exact(ap a (eissect e x)).
Defined.
End Cochains.
Section Relations.
Universe u w.
Context `{Univalence}{X Y:Type@{u}}{XS YS:Set}(e:XS<~>X)(k:YS<~>Y)(f:X->Y)(s:XS->YS)
 (h:forall x,k(s x)=f(e x))(Z:pType@{Set}).
Let LX:=C.group@{u Set w w} X Z. Let LY:=C.group@{u Set w w} Y Z.
Let SX:=C.group@{Set Set Set Set} XS Z. Let SY:=C.group@{Set Set Set Set} YS Z.
Let ax:GroupHomomorphism SX LX:=C.pull e^-1 Z. Let ay:GroupHomomorphism SY LY:=C.pull k^-1 Z.
Let geo:GroupHomomorphism LY LX:=C.pull f Z. Let finite:GroupHomomorphism SY SX:=C.pull s Z.
Definition commutes (a:SY):geo(ay a)=ax(finite a).
Proof. strip_truncations. apply(ap tr),path_forall. intro x. exact(ap a (inverse_square e k f s h x)). Defined.
Definition injective (checks:forall a b,finite a=finite b->a=b):forall a b,geo a=geo b->a=b:=
 R.diagonal geo finite ay ax commutes (R.surject (Build_Equiv _ _ _ (lift_equiv k Z)))
 (fun a b=>equiv_inj (Build_Equiv _ _ _ (lift_equiv e Z))) checks.
End Relations.
Section Axes.
Universe u w.
Context `{Univalence}{X Y T:Type@{u}}{XS YS TS:Set}(e:XS<~>X)(k:YS<~>Y)(j:TS<~>T)
 (f:X->Y)(q:XS->YS)(h:forall x,k(q x)=f(e x))(g:X->T)(r:XS->TS)(n:forall x,j(r x)=g(e x))(Z:pType@{Set}).
Let LX:=C.group@{u Set w w} X Z. Let LY:=C.group@{u Set w w} Y Z. Let LT:=C.group@{u Set w w} T Z.
Let SX:=C.group@{Set Set Set Set} XS Z. Let SY:=C.group@{Set Set Set Set} YS Z. Let ST:=C.group@{Set Set Set Set} TS Z.
Let liftX:SX<~>LX:=Build_Equiv _ _ _ (lift_equiv e Z).
Let liftY:SY<~>LY:=Build_Equiv _ _ _ (lift_equiv k Z).
Let liftT:ST<~>LT:=Build_Equiv _ _ _ (lift_equiv j Z).
Definition axis:=@R.axis _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (@commutes H X Y XS YS e k f q h Z)(@commutes H X T XS TS e j g r n Z)
 (R.surject liftY)(R.surject liftT)(equiv_isequiv liftX).
End Axes.
End SmallClassTransfer.
