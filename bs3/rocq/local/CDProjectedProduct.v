From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HSpace.
From HoTT.Spaces Require Import Spheres.
Require HopfStage.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDProjectedProduct.
Local Notation A := (psphere@{Set} 3).
Local Notation m := (@hspace_op A HopfStage.sphere3_hspace).

(** Truncation elimination allows the family to live above the universe
    of the source sphere. *)
Local Definition extend@{u +} `{Univalence} (F:A->Type@{u}) (small:forall a,IsTrunc 1 (F a))
  (seed:F (point A)) (a:A) : F a :=
  @Trunc_rec 1 _ (F a) (small a) (fun p=>transport F p seed)
    (@center _ (@isconnected_paths _ 1 A (isconnected_sn 1) (point A) a)).
Local Definition extend_at_point@{u +} `{Univalence} (F:A->Type@{u}) (small:forall a,IsTrunc 1 (F a))
  (seed:F (point A)) : extend F small seed (point A) = seed.
Proof.
  unfold extend. exact (ap (@Trunc_rec 1 _ _ (small _) (fun p=>transport F p seed))
    (@contr _ (@isconnected_paths _ 1 A (isconnected_sn 1) (point A) (point A)) (tr 1))).
Defined.

Section Descent.
Universe ur ub.
Context `{Univalence} {R:Type@{ur}} {B:pType@{ub}} (t:Tr 2 R->B)
  (q:A->R) (k:Tr 2 R) (v:forall x:A,tr(q x)=k) (end_at:t k=point B)
  (r:forall y:R,point B=t(tr y)) (e:A <~>* loops B)
  (calibration:forall x, (r (q x) @ ap t (v x)) @ end_at=e x).

(** Only the projected product is prescribed. No multiplication on R,
    Weyl action data, or choice of nullhomotopies on individual rows is
    an input. The parameter a lives in a two-connected type. *)
Context (L:A->R->R) (at_projection:forall a x,L a (q x)=q(m a x)).
Local Notation unit := (point A).
Let move_tr (a:A) (y:R) : @tr 2 R (L a y)=tr (L unit y) :=
  extend (fun b:A=>@tr 2 R (L b y)=tr (L unit y)) (fun b=>_) 1 a.
Local Definition move_at_unit (y:R):move_tr unit y=1 :=
  extend_at_point (fun b:A=>@tr 2 R (L b y)=tr (L unit y)) (fun b=>_) 1.
Let endpoint (a x:A) : @tr 2 R (L a (q x))=k :=
  ap tr (at_projection a x) @ v (m a x).
Local Definition compare_endpoints (a x:A) :
  move_tr a (q x) @ endpoint unit x=endpoint a x.
Proof.
  refine (extend (fun b=>move_tr b (q x) @ endpoint unit x=endpoint b x) (fun b=>_) _ a).
  rewrite move_at_unit. apply concat_1p.
Defined.
Local Definition follow (y z:R) (p:y=z) (c:tr z=k) :
  r y @ ap t (ap tr p @ c) = r z @ ap t c.
Proof. destruct p. rewrite concat_1p. reflexivity. Defined.
Local Definition read_endpoint (a x:A) :
  (r (L a (q x)) @ ap t (endpoint a x)) @ end_at=e (m a x) :=
  whiskerR (follow _ _ (at_projection a x) (v (m a x))) end_at
    @ calibration (m a x).
Local Definition cancel_common {X:Type} {b z w u:X}
  (p:b=z) (s:z=w) (v':w=u) (d:u=b) (r':b=w) :
  (p @ s) @ r'^ = (((p @ (s @ v')) @ d) @ ((r' @ v') @ d)^).
Proof. destruct d,v',s. hott_simpl. Defined.
Definition factor (a:A)(y:R) : loops B :=
  (r (L a y) @ ap t (move_tr a y)) @ (r (L unit y))^.
Definition factor_beta (a x:A) :
  factor a (q x) = e (m a x) @ (e x)^.
Proof.
  unfold factor.
  refine (cancel_common _ _ (ap t (endpoint unit x)) end_at _ @ _).
  pose (p:=ap_pp t (move_tr a (q x)) (endpoint unit x)).
  pose (h:=p^ @ ap (ap t) (compare_endpoints a x)).
  refine ((whiskerR (whiskerL _ h) end_at @ read_endpoint a x)
    @@ ap inverse (read_endpoint unit x @ ap e (left_identity x))).
Defined.
Definition agreement
  (kill:forall f:R->loops B,forall x, f (q x)=f (q unit)) :
  forall a x,e(m a x)=e a @ e x.
Proof.
  intros a x. apply moveL_pM.
  refine ((factor_beta a x)^ @ kill (factor a) x @ factor_beta a unit @ _).
  rewrite (right_identity a), (point_eq e). apply concat_p1.
Defined.
End Descent.
End CDProjectedProduct.
