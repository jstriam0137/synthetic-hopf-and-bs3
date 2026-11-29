From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Truncations Require Import Constant.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require RealizeLoopTransfer.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module CharacterRealization.
Definition raw_iso `{Univalence} (X:pType)(t:IsTrunc 1 X):GroupIsomorphism (@LoopGroup X t) (Pi1 X).
Proof.
 snapply Build_GroupIsomorphism'.
 - exact (@equiv_tr 0 (loops X) _).
 - intros p q;reflexivity.
Defined.
Section Realization.
Context `{Univalence}(X Y:pType)(cx:IsConnected(Tr 0)X)(ty:IsTrunc 1 Y).
Definition realize (h:GroupHomomorphism (Pi1 X)(Pi1 Y)):
 {f:X->*Y & forall g:Pi1 X,fmap Pi1 f g=h g}.
Proof.
 pose(X':=pTr 1 X). pose(tx:=istrunc_truncation 1 X).
 pose(ux:=raw_iso X' tx). pose(uy:=raw_iso Y ty). pose(pitr:=grp_iso_pi_Tr 0 X).
 pose(u:=grp_homo_compose (grp_iso_inverse uy)
  (grp_homo_compose h (grp_homo_compose (grp_iso_inverse pitr) ux))).
 pose(connected:=@isconnected_trunc X 0 1 cx).
 pose(f:=RealizeLoopTransfer.RealizeLoopTransfer.realized X' Y connected tx ty u (grp_homo_op u)).
 pose(a:=RealizeLoopTransfer.RealizeLoopTransfer.at_point X' Y connected tx ty u (grp_homo_op u)).
 pose(k:=Build_pMap (f o (@tr 1 X)) a:X->*Y). exists k.
 intros g. revert g. simple refine (Trunc_ind _ _). intro p.
 change (tr (a^ @ (ap (f o (@tr 1 X)) p @ a))=h(tr p)).
 rewrite (ap_compose (@tr 1 X) f p).
 refine (ap tr (concat_p_pp _ _ _ @ RealizeLoopTransfer.RealizeLoopTransfer.on_loops X' Y connected tx ty u (grp_homo_op u) (ap tr p)) @ _).
 change (uy((grp_iso_inverse uy) (h ((grp_iso_inverse pitr) (tr(ap tr p)))))=h(tr p)).
 refine (eisretr uy _ @ ap h _).
 assert(q:pitr(tr p)=tr(ap tr p)).
 { change (@tr 0 _ (1^ @ (ap (@tr 1 X) p @ 1))=tr(ap tr p)). hott_simpl. }
 exact(ap (grp_iso_inverse pitr) q^ @ eissect pitr (tr p)).
Defined.
End Realization.
Section Detection.
Context `{Univalence}{X Y:Type}(x:X)(cx:IsConnected(Tr 0)X)(ty:IsTrunc 1 Y)(f g:X->Y)
 (b:f x=g x)(comm:forall p:x=x,ap f p @ b=b @ ap g p).
Local Definition route y(p:x=y):f y=g y:=(ap f p)^ @ (b @ ap g p).
Local Definition routes_agree y(p q:x=y):route y p=route y q.
Proof. destruct p. unfold route. cbn. refine(concat_1p _ @ concat_p1 _ @ _). apply moveL_Vp. apply comm. Defined.
Definition detect : f==g:=fun y=>@merely_rec_hset _ _ (route y) _ (routes_agree y)
 (@merely_path_is0connected _ X cx x y).
End Detection.
Local Definition unbase {Y:Type}{a b y:Y}(p:a=y)(q:b=y)(l:a=a)(r:b=b)
 (eqv:p^ @ (l@p)=q^ @ (r@q)):l@(p@q^)=(p@q^)@r.
Proof. destruct p,q. rewrite !concat_1p,!concat_p1 in eqv. hott_simpl. Defined.
Definition equal_maps `{Univalence}{X Y:pType}(cx:IsConnected(Tr 0)X)(ty:IsTrunc 1 Y)
 (f g:X->*Y)(e:forall p:Pi1 X,fmap Pi1 f p=fmap Pi1 g p):f==g.
Proof.
 apply(detect (point X) cx ty f g (point_eq f @ (point_eq g)^)). intro p.
 apply unbase. exact (equiv_inj (equiv_tr 0 (loops Y)) (e(tr p))).
Defined.
End CharacterRealization.
