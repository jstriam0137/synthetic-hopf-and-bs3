From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require Import SimplyConnectedUnloop.
Require RealizeLoopTransfer.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module DoubleLoopRealization.
Module R:=RealizeLoopTransfer.RealizeLoopTransfer.
Section Maps.
Context `{Univalence}(X Y:pType)(cx:IsConnected (Tr 1) X)(tx:IsTrunc 2 X)(ty:IsTrunc 2 Y).
Let XL:=loops X.
Let YL:=loops Y.
Let cx':IsConnected (Tr 0) XL:=@isconnected_paths _ 0 X cx _ _.
Let tx':IsTrunc 1 XL:=@istrunc_paths X 1 tx _ _.
Let ty':IsTrunc 1 YL:=@istrunc_paths Y 1 ty _ _.
Context (u:GroupHomomorphism (@LoopGroup XL tx') (@LoopGroup YL ty')).
Definition realize : {f:X->*Y & forall t,fmap loops (fmap loops f) t=u t}.
Proof.
 pose (g:=R.realized XL YL cx' tx' ty' u (grp_homo_op u)).
 pose (b:=R.at_point XL YL cx' tx' ty' u (grp_homo_op u)).
 pose (h:=Build_pMap g b:XL->*YL).
 destruct (unloop X Y cx ty h) as [f p]. exists f. intro t.
 refine (ap (fun z:XL->*YL=>fmap loops z t) p @ _).
 exact (concat_p_pp b^ (ap g t) b @ R.on_loops XL YL cx' tx' ty' u (grp_homo_op u) t).
Defined.
End Maps.
End DoubleLoopRealization.
