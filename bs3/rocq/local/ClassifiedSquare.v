From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace HomotopyGroup EMSpace.
Require PullbackClassifier ClassRestrictionTransfer.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module ClassifiedSquare.
Local Notation H2:=CohomologyClassGroup.CohomologyClassGroup.group.
Local Notation pull:=CohomologyClassGroup.CohomologyClassGroup.pull.
Local Notation c:=ChartClassifier.ChartClassifier.classify.
Local Notation bm:=ChartClassifier.ChartClassifier.bmap.
Local Notation pi:=ChartClassifier.ChartClassifier.pi.
Local Opaque ChartClassifier.ChartClassifier.classify.
Local Notation eqv:=PullbackClassifier.PullbackClassifier.equiv.
Local Opaque ChartClassifier.ChartClassifier.bmap.
Section Diagonal.
Context `{Univalence}{X:pType}{Y:pType}(cx:IsConnected(Tr 0)X)(cy:IsConnected(Tr 0)Y)
 {G:Group}{K:Group}(ex:GroupIsomorphism(Pi1 X)G)(ey:GroupIsomorphism(Pi1 Y)K)(tx:IsTrunc 1(Tr 2 X))(ty:IsTrunc 1(Tr 2 Y))
 (f:X->*Y)(g:GroupHomomorphism G K)(sg:forall x,ey(pi f x)=g(ex x))(Z:pType)(hz:IsTrunc 2 (loops Z)).

Definition aligned :=
 @ClassRestrictionTransfer.ClassRestrictionTransfer.diagonal _ _ _ _ _ _ _ _
 (PullbackClassifier.PullbackClassifier.natural cx cy ex ey f g sg Z).
Definition diagonal := aligned
 (ClassRestrictionTransfer.ClassRestrictionTransfer.surject
   (Build_Equiv _ _ _ (eqv Y cy ey ty Z hz)))
 (fun x y => equiv_inj (Build_Equiv _ _ _ (eqv X cx ex tx Z hz))).
End Diagonal.
Section Axis.
Context `{Univalence}{U:pType}{L:pType}{T:pType}(cu:IsConnected(Tr 0)U)(cl:IsConnected(Tr 0)L)(ct:IsConnected(Tr 0)T)
 {Gu:Group}{Gl:Group}{Gt:Group}(eu:GroupIsomorphism(Pi1 U)Gu)(el:GroupIsomorphism(Pi1 L)Gl)(et:GroupIsomorphism(Pi1 T)Gt)
 (tu:IsTrunc 1(Tr 2 U))(tt:IsTrunc 1(Tr 2 T))(l:U->*L)(t:U->*T)
 (bl:GroupHomomorphism Gu Gl)(bt:GroupHomomorphism Gu Gt)
 (sl:forall x,el(pi l x)=bl(eu x))(st:forall x,et(pi t x)=bt(eu x))(Z:pType)(hz:IsTrunc 2 (loops Z)).
Definition aligned_axis :=
 @ClassRestrictionTransfer.ClassRestrictionTransfer.axis _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (PullbackClassifier.PullbackClassifier.natural cu cl eu el l bl sl Z)
 (PullbackClassifier.PullbackClassifier.natural cu ct eu et t bt st Z).
Definition chart (generates:forall x,merely(hfiber (pull(c L cl el)Z) x)):= aligned_axis generates
 (ClassRestrictionTransfer.ClassRestrictionTransfer.surject
 (Build_Equiv _ _ _ (eqv T ct et tt Z hz)))
 (eqv U cu eu tu Z hz).
End Axis.
End ClassifiedSquare.
