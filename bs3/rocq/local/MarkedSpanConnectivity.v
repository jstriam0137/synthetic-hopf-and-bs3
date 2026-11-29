From HoTT Require Import Basics Types HSet Pointed Truncations.
Require GroupoidFiberTotal ConnectivityUniverses.
Local Open Scope path_scope.
Module MarkedSpanConnectivity.
Section Cells.
Context `{Univalence}{I:Type}(F:I->Type)(A D:I->Type).
Local Notation J:=(fun i=>(A i*D i)%type).
Let mark (M:I->Type):={w:sig F & M w.1}.
Local Definition connected (f:forall i,IsConnected(Tr 0)(F i))(M:I->Type)(c:IsConnected(Tr 0)(sig M)):
 IsConnected(Tr 0)(mark M):=
 @isconnected_equiv' (Tr 0) _ _ (GroupoidFiberTotal.GroupoidFiberTotal.swap F M)
 (@isconnected_sigma (Tr 0) _ _ c (fun m=>f m.1)).
Definition close {L Z:Type}
 (use:IsConnected(Tr 0)(mark J)->IsConnected(Tr 0)(mark A)->IsConnected(Tr 0)(mark D)->
  IsConnected(Tr 0)L->IsConnected(Tr 0)(sig F)->Z)
 (f:forall i,IsConnected(Tr 0)(F i))(cj:IsConnected(Tr 0)(sig J))(ca:IsConnected(Tr 0)(sig A))
 (cd:IsConnected(Tr 0)(sig D))(cl:IsConnected(Tr 0)L)(ci:IsConnected(Tr 0)I):Z:=
 use (ConnectivityUniverses.ConnectivityUniverses.change 0 _ (connected f J cj))
 (ConnectivityUniverses.ConnectivityUniverses.change 0 _ (connected f A ca)) (ConnectivityUniverses.ConnectivityUniverses.change 0 _ (connected f D cd))
 cl (@isconnected_sigma (Tr 0) _ _ ci f).
End Cells.
End MarkedSpanConnectivity.
