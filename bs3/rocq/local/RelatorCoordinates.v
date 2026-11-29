From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import PointwiseAbelianMaps.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module RelatorCoordinates.
Definition even {A:Group}(x:A):=merely{t:A & t*t=x}.
Definition even_one (A:Group):even (@mon_unit A _):=tr(mon_unit;grp_unit_l _).
Definition even_map {A B:Group}(f:GroupHomomorphism A B){x:A}(e:even x):even(f x).
Proof. refine(Trunc_functor (-1) _ e). intros [t p]. exists(f t). exact((grp_homo_op f t t)^ @ ap f p). Defined.
Definition even_diff {A B:Group}(f:GroupHomomorphism A B)(a b:A)(e:even(a*inv b)):even(f a*inv(f b)).
Proof. rewrite <-grp_homo_inv,<-grp_homo_op. exact(even_map f e). Defined.
Definition agree {G:Group}(a b:G)(p:a*inv b=mon_unit):a=b.
Proof. apply (grp_cancelR (inv b))^-1. exact(p @ (grp_inv_r b)^). Defined.
Record residue (G D:Group):Type:={
 witness:G->D->Type;
 lifts:forall g,merely{d:D & witness g d};
 difference:forall g h d e,witness g d->witness h e->merely(witness (g*inv h)(d*inv e));
 detects:forall g d,witness g d->even d->g=mon_unit
}.
Arguments witness {G D} _ _ _.
Arguments lifts {G D} _ _.
Arguments difference {G D} _ {g h d e} _ _.
Arguments detects {G D} _ {g d} _ _.
Definition detected {G D:Group}(R:residue G D){g h:G}{a b:D}
 (r:witness R g a)(s:witness R h b)(q:even(a*inv b)):g=h.
Proof. pose proof(difference R r s) as d. simple refine (Trunc_rec _ d). intro w. exact(agree g h (detects R w q)). Defined.
Definition equal_value {G D:Group}(R:residue G D){g h:G}{a:D}(r:witness R g a)(s:witness R h a):g=h.
Proof. apply(detected R r s). rewrite grp_inv_r. apply even_one. Defined.
Definition generates {G D:Group}(R:residue G D)(f:D->G)(v:D->D)(undo:D->D)(sec:forall d,v(undo d)=d)
 (cert:forall a,witness R(f a)(v a)) (g:G):merely(hfiber f g).
Proof. pose proof(lifts R g) as k. strip_truncations. destruct k as [d w]. apply tr. exists(undo d).
 refine(equal_value R _ w). exact(transport (witness R(f(undo d)))(sec d) (cert(undo d))).
Defined.
Section Components.
Context (A:AbGroup).
Local Notation AA:=(grp_prod A A).
Local Notation a1:=(@grp_prod_pr1 A A).
Local Notation a2:=(@grp_prod_pr2 A A).
Definition mixed:GroupHomomorphism AA AA:=grp_prod_corec a2 (pointwise_product (pointwise_inverse a1)(pointwise_inverse a2)).
Definition recover:GroupHomomorphism AA AA:=grp_prod_corec (pointwise_product (pointwise_inverse a1)(pointwise_inverse a2)) a1.
Definition recover_mixed (q:AA):recover(mixed q)=q.
Proof. destruct q as [s t]. apply path_prod; [|reflexivity].
 change (inv t * inv(inv s * inv t)=s). rewrite grp_inv_op,!grp_inv_inv. apply grp_inv_V_gg.
Defined.
Definition mixed_recover (q:AA):mixed(recover q)=q.
Proof. destruct q as [e d]. apply path_prod; [reflexivity|].
 change (inv(inv e * inv d)*inv e=d). rewrite grp_inv_op,!grp_inv_inv. apply grp_inv_gg_V.
Defined.
End Components.
Section Assembly.
Context `{Funext}(A:AbGroup)(L T U:AbGroup)(Rl:residue L A)(Rt:residue T A)(Ru:residue U (grp_prod A A))
 (alpha:A->L)(beta:A->T)(u:L*T->U)
 (al:forall a,witness Rl(alpha a)a)(be:forall b,witness Rt(beta b)(inv b))
 (ax:forall s t,witness Ru(u(alpha s,beta t))(mixed A (s,t)))
 (null_even:forall d,witness Ru mon_unit d->even d).
Definition left_generation:=generates Rl alpha idmap idmap (fun _=>1) al.
Definition right_generation:=generates Rt beta inv inv grp_inv_inv be.
Definition axial_surj (z:U):merely(hfiber u z).
Proof.
 pose proof(lifts Ru z) as k. strip_truncations. destruct k as [d w].
 pose(p:=recover A d). apply tr. exists(alpha(fst p),beta(snd p)).
 refine(equal_value Ru _ w).
 pose(q:=mixed_recover A d). exact(transport (witness Ru _) q (ax(fst p)(snd p))).
Defined.
Local Definition even_of_equal {g h:U}{d e:grp_prod A A}(a:witness Ru g d)(b:witness Ru h e)(same:g=h):
 even(d*inv e).
Proof. destruct same. pose proof(difference Ru a b) as k. strip_truncations.
 exact(null_even _ (transport (fun z=>witness Ru z _) (grp_inv_r g) k)).
Defined.
Definition axial_inj (p q:L*T)(same:u p=u q):p=q.
Proof.
 destruct p as [x y],q as [x' y']. pose proof(left_generation x) as l. pose proof(left_generation x') as l'.
 pose proof(right_generation y) as t. pose proof(right_generation y') as t'. strip_truncations.
 destruct l as [a p],l' as [b q],t as [c s],t' as [d t]. destruct p,q,s,t.
 pose(w:=even_of_equal (ax a c)(ax b d) same).
 pose(back:=even_diff (recover A) (mixed A (a,c))(mixed A (b,d)) w).
 rewrite !recover_mixed in back. apply path_prod.
 - apply(detected Rl (al a)(al b)). exact(even_diff (@grp_prod_pr1 A A) (a,c)(b,d) back).
 - apply(detected Rt (be c)(be d)).
   exact(even_diff (pointwise_inverse (@grp_prod_pr2 A A)) (a,c)(b,d) back).
Defined.
Definition axial_equivalence:IsEquiv u.
Proof. apply isequiv_surj_emb; [|exact(isembedding_isinj_hset u axial_inj)].
 intro x. exact(contr_inhabited_hprop _ (axial_surj x)).
Defined.
End Assembly.
End RelatorCoordinates.
