From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import Join Suspension HSpaceS1.
From HoTT.Homotopy Require Import HomotopyGroup PinSn.
From HoTT.Spaces Require Import Spheres Circle Int Nat.Core.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
Require HopfStage ProjectivePlane SuspendedComplexHopf CDSquareDifference.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDLongitudeSign.
Module D:=CDSquareDifference.CDSquareDifference.
Module S:=SuspendedComplexHopf.SuspendedComplexHopf.
Definition loop3 {X} (x:X):=idpath (idpath x)=idpath (idpath x).
Definition map3 {X Y}(f:X->Y){x:X}(u:loop3 x):loop3 (f x):=ap (ap (ap f)) u.
Local Definition compose2 {X Y Z}(f:X->Y)(g:Y->Z){x:X}(u:D.loop2 x):
  ap (ap (g o f)) u=ap (ap g) (ap (ap f) u).
Proof.
  refine ((concat_p1 _)^ @ concat_Ap (@ap_compose _ _ _ f g x x) u @ concat_1p _ @ _).
  exact (ap_compose (ap f) (ap g) u).
Defined.
Local Definition compose3 {X Y Z}(f:X->Y)(g:Y->Z){x:X}(u:loop3 x):
  map3 (g o f) u=map3 g (map3 f u).
Proof.
  refine ((concat_p1 _)^ @ concat_Ap (@compose2 _ _ _ f g x) u @ concat_1p _ @ _).
  exact (ap_compose (ap (ap f)) (ap (ap g)) u).
Defined.
Local Definition along_map {X Y}{f g:X->Y}(p:f=g)(x:X)(u:loop3 x):
  transport (@loop3 Y) (apD10 p x) (map3 f u)=map3 g u.
Proof. destruct p. reflexivity. Defined.
Local Definition three_natural `{Funext} {X Y}{f g:X->Y}(h:f==g)(x:X)(u:loop3 x):
  transport (@loop3 Y) (h x) (map3 f u)=map3 g u :=
  transport2 (@loop3 Y) (apD10_path_forall f g h x)^ _ @ along_map (path_forall f g h) x u.
Definition triple_map_equiv {X Y} (e:X->Y)(t:IsTruncMap 1 e)(x:X):
  IsEquiv (@map3 _ _ e x).
Proof.
  refine (@isequiv_ap_isembedding _ _ (@ap _ _ (@ap _ _ e x x) 1 1) _ 1 1).
Defined.
Definition lift_sign `{Funext} {X Y} (e:X->Y)(t:IsTruncMap 1 e)(f:Y->Y)
  (h:f o e==e) (x:X)(u:loop3 (e x)):
  transport (@loop3 Y) (h x) (map3 f u)=u.
Proof.
  revert u. srapply (equiv_ind (Build_Equiv _ _ _ (triple_map_equiv e t x))). intro w.
  exact (ap (transport (@loop3 Y) (h x)) (compose3 e f w)^ @ three_natural h x w).
Defined.

Section Sphere.
Context `{Univalence}.
Local Notation C:=(Sphere@{Set} 1).
Local Notation B:=(Sphere@{Set} 2).
Local Notation A:=(Sphere@{Set} 3).
Local Notation bar:=HopfStage.complex_conj.
Local Notation neg:=HopfStage.complex_neg.
Definition first:=susp_neg C o functor_susp bar.
Definition second:=functor_susp (fun z:C=>neg (bar z)).
Local Definition reverse (z:B):functor_susp bar z=susp_neg C z :=
  functor2_susp (susp_neg_stable Empty) z @ susp_neg_stable (Sphere 0) z.
Local Definition first_id (x:B):first x=x :=
  ap (susp_neg C) (reverse x) @ susp_neg_inv C x.
Local Definition second_hopf (x:A):second (S.eta x)=S.eta x :=
  functor2_susp (fun z=>HopfStage.complex_neg_id (bar z)) _ @ reverse _ @ S.hopf_reflection x.
Local Definition hopf_trunc:IsTruncMap 1 S.eta.
Proof.
  unfold S.eta. napply (istruncmap_compose 1 _ _).
  - intro b. napply (istrunc_equiv_istrunc _ (hfiber_fibration b ProjectivePlane.complex_hopf)).
    refine (conn_point_elim (-1) (fun y=>IsTrunc 1 (ProjectivePlane.complex_hopf y)) _ b).
    exact (istrunc_equiv_istrunc _ equiv_S1_Circle^-1).
  - intro y. apply istrunc_contr.
Defined.
Local Definition any_path (f:B->B)(h:forall x:A,f (S.eta x)=S.eta x)
  (z:B)(p:f z=z)(u:loop3 z):
  tr (transport (@loop3 B) p (map3 f u))=tr u :> Tr 0 (loop3 z).
Proof.
  pose (x:=@North (Sphere@{Set} 2)). 
  assert (q:merely (S.eta x=z)) by exact
    (@merely_path_is0connected _ _ (@isconnected_pred 0 B (isconnected_sn 0)) _ _).
  strip_truncations. destruct q.
  assert (v:merely (h x=p)).
  { exact (@merely_path_is0connected _ _ (@isconnected_paths _ 0 B (isconnected_sn 0) _ _) _ _). }
  strip_truncations. destruct v.
  exact (ap tr (lift_sign S.eta hopf_trunc f h x u)).
Defined.
(** Both longitude transformations act as the identity on π₃(S²) for
    every basepoint and every path returning the transformed basepoint. *)
Definition first_on_pi3 (z:B)(p:first z=z)(u:loop3 z) :=
  any_path first (fun x=>first_id (S.eta x)) z p u.
Definition second_on_pi3 (z:B)(p:second z=z)(u:loop3 z) :=
  any_path second second_hopf z p u.

Local Definition int_cancel (z:Int):(z+z=0)%int -> z=0%int.
Proof.
  destruct z as [n| |n]; intro h.
  - pose (q:=(ap int_neg (int_nat_add (S n) (S n)))^
      @ int_neg_add (posS n) (posS n) @ h). discriminate q.
  - reflexivity.
  - pose (q:=(int_nat_add (S n) (S n))^ @ h). discriminate q.
Defined.
Local Opaque pin_sn S.eta.
Local Definition sphere3_cancel (v:loop3 (point (psphere@{Set} 3)))
  (h:tr (v@v)=tr 1 :> Tr 0 _):tr v=tr 1 :> Tr 0 _.
Proof.
  pose (e:=pin_sn 2).
  apply (equiv_inj (equiv_groupisomorphism e)).
  refine (int_cancel (e (tr v)) _ @ (grp_homo_unit e)^).
  exact ((grp_homo_op e (tr v) (tr v))^ @ ap e h @ grp_homo_unit e).
Defined.
Definition sphere2_cancel (z:B)(u:loop3 z)
  (h:tr (u@u)=tr 1 :> Tr 0 _):tr u=tr 1 :> Tr 0 _.
Proof.
  pose (x:=point (psphere@{Set} 3)).
  assert (q:merely (S.eta x=z)) by exact
    (@merely_path_is0connected _ _ (@isconnected_pred 0 B (isconnected_sn 0)) _ _).
  strip_truncations. destruct q. revert u h.
  pose (m:=Build_Equiv _ _ _ (triple_map_equiv S.eta hopf_trunc x)).
  srapply (equiv_ind m). intros v h.
  assert (k:tr (m (v@v))=tr (m 1) :> Tr 0 _) by exact
    (ap tr (ap_pp (ap (ap S.eta)) v v) @ h).
  assert (l:tr (v@v)=tr 1 :> Tr 0 _) by exact
    ((ap tr (eissect m (v@v)))^ @ ap (Trunc_functor 0 m^-1) k @ ap tr (eissect m 1)).
  exact (ap (Trunc_functor 0 m) (sphere3_cancel v l)).
Defined.
Definition sphere2_inverse_fixed (z:B)(u:loop3 z)
  (h:tr u=tr u^ :> Tr 0 _):tr u=tr 1 :> Tr 0 _.
Proof.
  pose proof ((equiv_path_Tr (n:=-1) u u^)^-1 h) as k.
  strip_truncations. apply sphere2_cancel.
  exact (ap tr (whiskerR k u @ concat_Vp u)).
Defined.
End Sphere.
End CDLongitudeSign.
