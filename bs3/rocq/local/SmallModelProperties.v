From HoTT Require Import Basics Types HSet Pointed Truncations.
Local Open Scope path_scope.
Module SmallModelProperties.
Definition compare_trunc@{u v +} {X:Type@{u}}(s:IsSmall@{Set u} X)(n:trunc_index):
 Trunc@{Set} n (@smalltype _ s)<~>Trunc@{v} n X.
Proof.
 pose(e:=@equiv_smalltype _ s).
 pose(f:=@Trunc_rec n _ (Trunc@{v} n X) _ (tr o e):Trunc@{Set} n _->Trunc@{v} n X).
 pose(g:=@Trunc_rec n X (Trunc@{Set} n _) _ (tr o e^-1):Trunc@{v} n X->Trunc@{Set} n _).
 refine(equiv_adjointify f g _ _);simple refine(Trunc_ind _ _);intro x.
 - exact(ap tr (eisretr e x)).
 - exact(ap tr (eissect e x)).
Defined.
Definition connected@{u v +}{X:Type@{u}}(s:IsSmall@{Set u} X)(c:IsConnected(Tr@{v} 0)X):
 IsConnected(Tr@{Set} 0)(@smalltype _ s):=@contr_equiv' _ _ (compare_trunc s 0)^-1 c.
Definition one@{u v +}{X:Type@{u}}(s:IsSmall@{Set u} X)(c:IsTrunc 1(Trunc@{v} 2 X)):
 IsTrunc 1(Trunc@{Set} 2 (@smalltype _ s)):=@istrunc_equiv_istrunc _ _ (compare_trunc s 2)^-1 1 c.
End SmallModelProperties.
