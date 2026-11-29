From HoTT Require Import Basics Types Pointed Truncations Cubical.PathSquare.
From HoTT.Homotopy Require Import HSpaceS1 Hopf HomotopyGroup PinSn Suspension.
From HoTT.Spaces Require Import Spheres Int.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
Require HopfStage CDThirdReflection.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDThirdReflectionPole.
Module R:=CDThirdReflection.CDThirdReflection.
Module G:=R.G.
Module F:=R.F.
Module D:=R.D.
Local Notation C:=(psphere@{Set} 1).
Local Notation B:=(psphere@{Set} 2).
Local Notation bar:=HopfStage.complex_conj.
Local Notation lift:= (functor_susp bar).
Local Notation base:=(@North (Sphere@{Set} 1)).

Local Definition circle_inverse `{Univalence} (p:@North (Sphere 0)=North):
  ap bar p=p^.
Proof.
  apply moveL_1V.
  pose (a:=F.null_action (fun s=>sgop_s1 (bar s) s) HopfStage.complex_left_inverse p).
  pose proof (concat_Ap (fun z=>rightidentity_s1 z) (ap bar p)) as b.
  change (ap (fun z=>sgop_s1 z North) (ap bar p) @ 1 = 1 @ ap idmap (ap bar p)) in b.
  refine (whiskerR ((concat_1p _)^ @ whiskerL _ (ap_idmap _)^ @ b^ @ concat_p1 _) _ @ _).
  exact (whiskerL _ (ap_idmap _)^ @ (HopfStage.ap_multiply_conjugate p)^ @ a).
Defined.
Local Notation u:=(loop_susp_unit C).
Local Definition i:=point_eq u.
Local Definition gen (p:@North (Sphere 0)=North):D.loop2 base:=i^ @ ap u p @ i.
Local Definition square (x:C):ap lift (u x)=u (bar x).
Proof.
  change (ap lift (merid x @ (merid North)^)=merid (bar x) @ (merid North)^).
  rewrite ap_pp,ap_V,!functor_susp_beta_merid. reflexivity.
Defined.
Local Definition inverse_on_gen `{Univalence} (p:@North (Sphere 0)=North):
  ap (ap lift) (gen p)=(gen p)^.
Proof.
  pose (g:=@ap _ _ lift base base).
  pose (j:=ap g i). 
  assert (map_path:ap g (gen p)=j^ @ ap (g o u) p @ j).
  { unfold gen,j. rewrite !ap_pp,ap_V,(ap_compose u g p). reflexivity. }
  refine (map_path @ F.change_base eckmann_hilton j i (square North)
    (ap (g o u) p) (ap (u o bar) p) (concat_Ap square p) @ _).
  rewrite (ap_compose bar u p),circle_inverse,ap_V. unfold gen.
  rewrite !inv_pp,inv_V. apply concat_pp_p.
Defined.
Local Opaque pin_sn.
Definition inverse_on_pi2 `{Univalence} (v:Tr 0 (D.loop2 base)):
  Trunc_functor 0 (ap (ap lift)) v =Trunc_functor 0 inverse v.
Proof.
  pose (e:=@grp_iso_Pi_connected_hspace _ 0 C _ _).
  revert v. srapply (equiv_ind (equiv_groupisomorphism e)). intro x.
  strip_truncations. cbn. rewrite concat_p_pp.
  change (tr (ap (ap lift) (gen x))=tr (gen x)^ :>Tr 0 _).
  exact (ap tr (inverse_on_gen x)).
Defined.
Local Definition cancel `{Univalence} (v:D.loop2 base) (h:tr (v@v)=tr 1:>Tr 0 _):
  tr v=tr 1 :>Tr 0 _.
Proof.
  pose (e:=pin_sn 1). apply (equiv_inj (equiv_groupisomorphism e)).
  refine (G.int_cancel (e (tr v)) _ @ (grp_homo_unit e)^).
  exact ((grp_homo_op e (tr v) (tr v))^ @ ap e h @ grp_homo_unit e).
Defined.
Definition fixed `{Univalence} (v:D.loop2 base) (h:ap (ap lift) v=v):merely (v=1).
Proof.
  assert (at_inverse:tr v^=tr v :>Tr 0 _) by exact ((inverse_on_pi2 (tr v))^ @ ap tr h).
  pose proof ((equiv_path_Tr (n:=-1) _ _)^-1 at_inverse) as k. strip_truncations.
  refine ((equiv_path_Tr (n:=-1) _ _)^-1 (cancel v _)).
  exact (ap tr (whiskerL v k^ @ concat_pV v)).
Defined.
Definition uniform_null `{Univalence} 
  (d:forall A:Type@{Set},Susp A->D.loop2 (@North (Susp A))):
  merely (forall s,d (Sphere 0) s=1).
Proof.
  pose proof (fixed (d (Sphere 0) North) (R.natural d (equiv_susp_neg Empty) North)) as k.
  strip_truncations. exact (R.uniform_null d k).
Defined.
End CDThirdReflectionPole.
