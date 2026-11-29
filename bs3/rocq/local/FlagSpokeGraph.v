From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags.
Require SpokeEdgeReduction OctahedralCarriers PlaneCofiber.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagSpokeGraph.
Definition groupoid `{Univalence}{D:Type}(b:merely (D<~>Bool)):IsTrunc 1 (Join Bool D).
Proof. strip_truncations. exact (istrunc_equiv_istrunc _ ((equiv_functor_join equiv_idmap b)^-1 oE PlaneCofiber.to_square)). Defined.

Definition bounded {D:Type}(n:Bool)(d:D)(z:Bool+D):Type :=
 match z with inl b=>b = n | inr s=>s = d end.
Definition incident {D:Type}(n:Bool)(d:D)(x y:Bool+D):
 bounded n d x->bounded n d y->SpokeEdgeReduction.SpokeEdgeReduction.adjacent x y.
Proof. destruct x,y;cbn;intros lhs rhs;try exact tt;exact (lhs @ rhs^). Defined.
Definition adjacent_prop {D:Type}{hd:IsHSet D}(x y:Bool+D):IsHProp(SpokeEdgeReduction.SpokeEdgeReduction.adjacent x y).
Proof. destruct x,y;exact _. Defined.

Section Flag.
Context `{Funext}{I D:Type}(L:I->Type)(hD:IsHSet D).
Local Existing Instance hD.
Local Notation P := (signed_axis_presentation I L).
Context {V E:Type}(l r:E->V)(physical:V->flag_vertex P)(index:E->flag_edge P)
 (src:forall e,physical(l e)=flag_src P(index e))(dst:forall e,physical(r e)=flag_tgt P(index e)).
Local Notation sub := (OctahedralCarriers.OctahedralCarriers.subedge L).
Local Notation rank := (CapFlagCarriers.CapFlagCarriers.rank_vertex L).
Local Notation which := OctahedralCarriers.OctahedralCarriers.endrank.
Local Notation side := OctahedralCarriers.OctahedralCarriers.side.
Context (cover:forall e,merely {t:flag_triangle P & {k:side & sub t k=e}})
 (read:Coeq l r->Join Bool D)(c:SharedAngularCode.SharedAngularCode.code l r read)
 (n:flag_triangle P->Bool)(d:flag_triangle P->D)
 (half:forall t,AngularSector.AngularSector.sector l r read (joinl(n t)))
 (valid:forall t,SharedAngularCode.SharedAngularCode.valid l r read c (n t) (half t))
 (labels:forall t k v,physical v=rank t k->bounded (n t) (d t) (c v).1)
 (member:forall t k v,physical v=rank t k->AngularSector.AngularSector.member (half t) v).
Local Definition source_rank (t:flag_triangle P)(k:side):flag_src P (sub t k)=rank t (which k true).
Proof. destruct k;reflexivity. Defined.
Local Definition target_rank (t:flag_triangle P)(k:side):flag_tgt P (sub t k)=rank t (which k false).
Proof. destruct k;reflexivity. Defined.
Local Definition certificates (e:E):merely {t:flag_triangle P & {k:side &
 (physical(l e)=rank t (which k true)) * (physical(r e)=rank t (which k false))}}%type.
Proof. pose proof (cover (index e)) as h. strip_truncations. destruct h as [t [k p]].
 exact (tr (t;(k;((src e @ ap (flag_src P) p^ @ source_rank t k),(dst e @ ap (flag_tgt P) p^ @ target_rank t k))))).
Defined.
Definition adjacency (e:E):SpokeEdgeReduction.SpokeEdgeReduction.adjacent (c (l e)).1 (c (r e)).1.
Proof.
 refine (@Trunc_rec (-1) _ _ (adjacent_prop _ _) _ (certificates e)).
 intros [t [k [p q]]]. exact (incident (n t) (d t) _ _ (labels t _ _ p) (labels t _ _ q)).
Defined.
Definition authorized (e:E):merely(SpokeEdgeReduction.SpokeEdgeReduction.authorized l r read c e).
Proof.
 pose proof (certificates e) as h. strip_truncations. destruct h as [t [k [p q]]].
 exact (tr(n t;(half t;(valid t,(member t _ _ p,member t _ _ q))))).
Defined.
Definition normalize (one:IsTrunc 1 (Join Bool D)) :=
 SpokeEdgeReduction.SpokeEdgeReduction.normalizes l r read c adjacency one authorized.
End Flag.
End FlagSpokeGraph.
