From HoTT Require Import Basics Types HFiber Pointed Truncations Colimits.Pushout.

From HoTT.Homotopy Require Import ClassifyingSpace HomotopyGroup Join WhiteheadsPrinciple.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces Require Import Circle.
Require Import TorsorCoordinates TorsorFundamentalGroup ProjectivePlane PlaneCofiber.
Require ChartClassifier OctahedralFrames.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module SmallOrbitPushout.
Module W:=OctahedralFrames.OctahedralFrames.
Module M:=W.M.
Module R:=W.R.
Module K:=ChartClassifier.ChartClassifier.
Definition issmall_in (A:Set):IsSmall@{Set _} A:=Build_IsSmall _ A equiv_idmap.
Definition issmall_equiv_issmall {A B:Type}(e:A<~>B)(s:IsSmall@{Set _} A):IsSmall@{Set _} B:=
 Build_IsSmall _ (@smalltype _ s) (e oE @equiv_smalltype _ s).
Definition sigma_closed_issmall {A:Type}(F:A->Type)(s:IsSmall@{Set _} A)(t:forall a,IsSmall@{Set _}(F a)):
 IsSmall@{Set _}(sig F).
Proof.
 exists {a:@smalltype _ s & @smalltype _ (t (@equiv_smalltype _ s a))}.
 exact (equiv_functor_sigma' (@equiv_smalltype _ s) (fun a=>@equiv_smalltype _ (t _))).
Defined.
Definition small_span {A B C:Type}(f:A->B)(g:A->C)
 (sa:IsSmall@{Set _} A)(sb:IsSmall@{Set _} B)(sc:IsSmall@{Set _} C):IsSmall@{Set _}(Pushout f g).
Proof.
 pose (a:=@equiv_smalltype _ sa). pose (b:=@equiv_smalltype _ sb). pose(c:=@equiv_smalltype _ sc).
 exists (Pushout (b^-1 o f o a) (c^-1 o g o a):Set).
 snapply equiv_pushout.
 - exact a.
 - exact b.
 - exact c.
 - intro x. exact (eisretr b (f (a x))).
 - intro x. exact (eisretr c (g (a x))).
Defined.
Section Geometry.
Context `{Univalence}.
Definition from_base {A B:Type}(f:A->B)(a:A)(ca:IsConnected (Tr 0) A)(cb:IsConnected(Tr 0) B)
 (full:IsEquiv (@ap A B f a a)):IsEquiv f.
Proof.
 apply isequiv_surj_emb.
 - intro b. apply contr_inhabited_hprop. 1:exact _.
   exact(Trunc_functor (-1) (fun p:f a=b=>(a;p)) (@merely_path_is0connected _ _ cb (f a) b)).
 - apply isembedding_isequiv_ap. intros x y.
   pose proof (@merely_path_is0connected _ _ ca a x) as p.
   pose proof (@merely_path_is0connected _ _ ca a y) as q.
   strip_truncations. destruct p,q. exact full.
Defined.
Universe z.
Definition of_loops (G:Group@{Set})(X:pType@{z})(c:IsConnected (Tr 0) X)(t:IsTrunc 1 X)
 (u:G<~>loops X)(mult:forall g h,u (@sg_op G _ g h)=u g @ u h):IsSmall@{Set _} X.
Proof.
 exists (pClassifyingSpace G:Set).
 pose (f:=@ClassifyingSpace_rec@{Set z Set} G X t (point X) u mult).
 refine (Build_Equiv _ _ f (from_base f bbase isconnected_classifyingspace c _)).
 snapply (cancelR_isequiv (@bloop@{Set Set} G)). 1:exact _.
 apply (isequiv_homotopic' u). intro g. exact (@ClassifyingSpace_rec_beta_bloop G X t (point X) u mult g)^.
Defined.
Definition torsors (G:Group@{Set}):IsSmall@{Set _}(group_torsors G).
Proof.
 simple refine (of_loops G [_,trivial_torsor G] (torsors_connected G) (torsors_one_type G) _ _).
 - exact (Build_Equiv _ _ (grp_iso_inverse (CharacterRealization.CharacterRealization.raw_iso [group_torsors G,trivial_torsor G] (torsors_one_type G))) _ oE
         Build_Equiv _ _ (grp_iso_inverse (torsor_pi_isom G)) _).
 - exact (grp_homo_op (grp_homo_compose
    (grp_iso_inverse (CharacterRealization.CharacterRealization.raw_iso [group_torsors G,trivial_torsor G] (torsors_one_type G)))
    (grp_iso_inverse (torsor_pi_isom G)))).
Defined.
Definition plane:IsSmall@{Set _} real_projective_plane.
Proof. eexists. exact (pointed_equiv_equiv projective_plane_double_cofiber)^-1%equiv. Defined.
Definition frame (T:R.base):IsSmall@{Set _}(W.frames_at T).
Proof. exact (issmall_in (W.frames_at T)). Defined.
Definition frames:IsSmall@{Set _} W.octahedral_frames := sigma_closed_issmall W.frames_at (torsors R.rotation_group) frame.
Definition overlap:IsSmall@{Set _} W.marked_overlap.
Proof.
 refine (issmall_equiv_issmall (M.overlap_coordinates W.frames_at) _).
 refine (sigma_closed_issmall _ frames _). intro x. apply issmall_in.
Defined.
Definition total (l:W.marked_overlap->real_projective_plane):IsSmall@{Set _}(Pushout l W.forget_marks):=
 small_span l W.forget_marks overlap plane frames.
End Geometry.
End SmallOrbitPushout.
