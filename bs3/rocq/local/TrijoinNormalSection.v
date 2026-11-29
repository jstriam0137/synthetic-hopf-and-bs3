From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Module TrijoinNormalSection.
Definition normal {N A D:Type}(n:N):
 eissect (equiv_trijoin_twist N A D) (joinl n)=1.
Proof.
 reflexivity.
Defined.
End TrijoinNormalSection.
