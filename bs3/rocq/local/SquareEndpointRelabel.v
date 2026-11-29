From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Homotopy Require Import Join.
From HoTT.Colimits Require Import Coeq GraphQuotient.
Require Import AxisCharts EquatorPolygon.
Require FlagNormalReversal SquareFlagNormalization.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareEndpointRelabel.
Definition evaluation {A B U V:Type}(F:U->V->(A<~>B)){u u':U}{v v':V}(p:u=u')(q:v=v')(x:A)(z:B)
 (b:forall i j, F i j x=z):
 ap10_equiv (ap011 F p q) x @ b u' v'=b u v.
Proof. destruct p,q. apply concat_1p. Defined.
Definition constant {A B U V:Type}(F:U->V->(A<~>B)){u u':U}{v v':V}(p:u=u')(q:v=v')(x:A)(z:B)
 (b:forall i j, F i j x=z):
 ap10_equiv (ap011 F p q) x=b u v @ (b u' v')^.
Proof. destruct p,q. exact (concat_pV _)^. Defined.
Module R:=FlagNormalReversal.FlagNormalReversal.R.
Module M:=FlagNormalReversal.FlagNormalReversal.M.
Module S:=SquareFlagNormalization.SquareFlagNormalization.
Section Flag.
Context `{Univalence}(T:R.base)(i:R.axes T)(d:M.diagonals T).
Local Opaque R.rotation_group R.axes R.signs.
Definition bridge (b:Bool):=S.bridge T i d (joinl b).
Definition at_pole (b:Bool):bridge b=1.
Proof.
 let x:=eval cbv beta iota zeta delta [bridge S.bridge FlagNormalReversal.FlagNormalReversal.sub_choice] in (bridge b) in
 lazymatch x with ap10_equiv (ap011 ?F ?p ?q) ?z =>
 let k:=type of p in let l:=type of q in lazymatch k with ?u=_=>lazymatch l with ?v=_=>
 exact (constant F p q z (F u v z) (fun i j=>1)) end end end.
Defined.
End Flag.
End SquareEndpointRelabel.
