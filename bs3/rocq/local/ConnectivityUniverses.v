From HoTT Require Import Basics Types Truncations.
Local Open Scope path_scope.
Module ConnectivityUniverses.
Definition change@{a b c} (n:trunc_index)(X:Type@{a})
 (connected:IsConnected (Tr@{b} n) X):IsConnected (Tr@{c} n) X.
Proof.
 pose(f:=@Trunc_rec n X (Trunc@{c} n X) _ (@tr n X):Trunc@{b} n X->Trunc@{c} n X).
 refine (Build_Contr _ (f(@center _ connected)) _).
 simple refine(Trunc_ind _ _). intro x. exact(ap f (@contr _ connected (tr x))).
Defined.
End ConnectivityUniverses.
