From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import HSpace HSpaceS1 Hopf Join Suspension.
From HoTT.Spaces Require Import Circle Spheres.
Require Import ProjectivePlane CoverSpan.
Require WindingClutch SpinAxis HopfSpinLift QuaternionicMaximalTorus.
From HoTT.WildCat Require Import Core.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

(** The flattening equivalence used by the complex Hopf construction,
    with the equator of its base and the two circle fibers distinguished. *)
Section Hopf.
Context `{Univalence} (C U:Type) (a:C->U->U)
  (left:forall c,IsEquiv (a c)) (right:forall u,IsEquiv (fun c=>a c u)).
Definition translated_hopf : Susp C -> Type :=
  Susp_rec U U (fun c => path_universe_uncurried (Build_Equiv _ _ _ (left c))).
Definition translated_total : sig translated_hopf <~> Join U U.
Proof.
  refine (_ oE equiv_pod_flatten (f:=const_tt C) (g:=const_tt C)
    (@Build_poDescent _ _ _ (const_tt C) (const_tt C)
      (Unit_ind U) (Unit_ind U) (fun c=>Build_Equiv _ _ _ (left c)))).
  snapply equiv_pushout.
  { cbn. refine (equiv_sigma_prod0 _ _ oE _ oE equiv_sigma_symm0 _ _).
    exact (equiv_functor_sigma_id (fun u=>Build_Equiv _ _ _ (right u))). }
  1,2: exact (equiv_contr_sigma (Unit_ind U)).
  1,2: reflexivity.
Defined.
Definition translated_projection : Join U U -> Susp C := pr1 o translated_total^-1.
End Hopf.

Definition translated_projection_at_circle `{Univalence}
  : translated_projection (Sphere@{Set} 1) (Sphere@{Set} 1) sgop_s1
      (fun c=>isequiv_hspace_left_op c) (fun c=>isequiv_hspace_right_op c)
    = @pr1 _ ProjectivePlane.complex_hopf o
        (pointed_equiv_equiv (pequiv_hopf_total_join (psphere 1)))^-1.
Proof. reflexivity. Defined.

Definition projection_relabels `{Univalence} (C U:Type)
  (a:C->U->U) (la:forall c, IsEquiv (a c)) (ra:forall u, IsEquiv (fun c=>a c u))
  (V:Type) (e:U<~>V) (b:C->V->V) (lb:forall c, IsEquiv (b c))
  (rb:forall v, IsEquiv (fun c=>b c v)) (h:forall c u,e (a c u)=b c (e u))
  (z:Join U U) :
  translated_projection C V b lb rb (functor_join e e z) =
    translated_projection C U a la ra z.
Proof.
  revert b lb rb h. induction V,e using equiv_induction. intros b lb rb h.
  assert (s:a=b) by exact (path_forall _ _ (fun c=>path_forall _ _ (h c))).
  destruct s. destruct (path_ishprop la lb), (path_ishprop ra rb).
  apply ap. apply functor_join_idmap.
Defined.

Local Notation circle := (psphere@{Set} 1).
Local Notation K := (pTr 2 (psphere@{Set} 2)).
Local Notation mu := sgop_s1.

Definition phase_coordinate `{Univalence} : circle <~>* loops K.
Proof.
  snapply Build_pEquiv'.
  - exact (equiv_path_inverse _ _ oE WindingClutch.equator_coordinates).
  - exact (ap inverse (concat_pV _)).
Defined.

Definition phase_coordinate_mult `{Univalence} (a x:circle) :
  phase_coordinate (mu a x) = phase_coordinate a @ phase_coordinate x.
Proof.
  pose (f:=phase_coordinate).
  assert (cancel:forall p q:loops K, q=p -> p^ @ q=1).
  { intros p q k. exact (whiskerL p^ k @ concat_Vp p). }
  pose (d:=fun a x:circle => (f a @ f x)^ @ f (mu a x)).
  assert (right:forall a, d a (point circle)=1).
  { intro b. apply cancel.
    exact (ap f (right_identity b) @
      (whiskerL (f b) (point_eq f) @ concat_p1 _)^). }
  pose (row:=fun a => @Build_pMap circle (loops K) (d a) (right a)).
  assert (hr:IsHSet (circle ->* loops K)).
  { exact (@istrunc_pmap _ (-1) 0 circle (loops K) (isconnected_sn (-1)) _). }
  assert (h:forall a, row a=pconst).
  { refine (conn_point_elim (-1) (A:=circle) (fun a=>row a=pconst) _).
    apply path_pforall. apply (@hspace_phomotopy_from_homotopy _ (loops K) circle (@ishspace_loops K)).
    intro b. apply cancel.
    exact (ap f (left_identity b) @
      (whiskerR (point_eq f) (f b) @ concat_1p _)^). }
  apply moveL_M1. exact (ap (fun g:circle ->* loops K=>g x) (h a)).
Defined.

Definition translated_phase `{Univalence} (k:K) (a:circle) (u:point K=k) :=
  phase_coordinate a @ u.

Section Phase.
Context `{Univalence} (k:K).
Let U := point K = k.
Let m := translated_phase k.
Let l : forall a, IsEquiv (m a) := fun a => equiv_isequiv (equiv_concat_l (phase_coordinate a) k).
Let r : forall u, IsEquiv (fun a => m a u) :=
  fun u => equiv_isequiv (equiv_concat_r u (point K) oE pointed_equiv_equiv phase_coordinate).
Let Hk := translated_hopf circle U m l.
Let D := fun b : Sphere@{Set} 2 => @tr 2 (Sphere@{Set} 2) b=k.
Let m0 : @paths K (tr North) (tr South) := SpinAxis.axis_meridian (Sphere@{Set} 1) North.

Local Definition natural_forms {X:Type}(P Q:X->Type){x y:X}(p:x=y)
  (f:P x->Q x) (g:P y->Q y) (h:forall u, transport Q p (f u)=g(transport P p u)):
  transport (fun z=>P z->Q z) p f=g.
Proof. destruct p. exact (path_forall _ _ h). Defined.

Local Definition act_cancels {A:Type}{n s w:A}(a b:n=s)(u:n=w):
  b^ @ u = a^ @ ((b @ a^)^ @ u).
Proof. destruct a. rewrite concat_p1. destruct b,u. reflexivity. Defined.

Definition phase_to_paths : forall b, Hk b -> D b.
Proof.
  snapply Susp_ind.
  - exact idmap.
  - exact (fun u => m0^ @ u).
  - intro c. apply natural_forms. intro u.
    refine (transport_paths_Fl (merid c) u @ act_cancels m0 (SpinAxis.axis_meridian _ c) u @ _).
    apply (whiskerL m0^). symmetry.
    change (transport (Susp_rec U U
      (fun a=>path_universe_uncurried (Build_Equiv _ _ _ (l a)))) (merid c) u = m c u).
    transport_to_ap. refine (ap (fun t=>transport idmap t u)
      (@Susp_rec_beta_merid circle Type@{Set} U U _ c) @ _).
    apply transport_path_universe.
Defined.

Definition phase_total (b:Sphere@{Set} 2) : Hk b <~> D b.
Proof.
  refine (Build_Equiv _ _ (phase_to_paths b) _). revert b. snapply Susp_ind.
  - apply isequiv_idmap.
  - exact (equiv_isequiv (equiv_concat_l m0^ k)).
  - intro c. apply path_ishprop.
Defined.
Definition joined_phase : Join U U <~> hfiber (@tr 2 (Sphere@{Set} 2)) k :=
  equiv_functor_sigma_id phase_total oE (translated_total circle U m l r)^-1.
End Phase.

Definition joined_phase_preserves_projection `{Univalence} (z:Join circle circle) :
  (joined_phase (point K) (functor_join phase_coordinate phase_coordinate z)).1 =
  ((pequiv_hopf_total_join circle)^-1 z).1.
Proof.
  apply projection_relabels.
  intros c u. exact (phase_coordinate_mult c u).
Defined.

Section Translation.
Context `{Univalence}.
Local Instance phase_hspace : IsHSpace K :=
  @ishspace_equiv_hspace _ _ (@ishspace_loops _) HopfSpinLift.spin_coeff_loops.
Local Instance Kconnected : IsConnected 0 K :=
  @isconnected_pred 0 _ (@isconnected_trunc (psphere@{Set} 2) 1 2 (isconnected_sn 0)).
Definition phase_center (v:loops K)(k:K) : k=k :=
  fmap loops (homogeneous_pt_id k) v.
Definition phase_center_at_origin (v:loops K) : phase_center v (point K)=v.
Proof. unfold phase_center. rewrite homogeneous_pt_id_beta'. exact ((fmap_id loops K) v). Defined.

Definition shift_phase {k:K} (p:k=k) : hfiber (@tr 2 (Sphere@{Set} 2)) k <~> hfiber (@tr 2 (Sphere@{Set} 2)) k :=
  equiv_functor_sigma_id (fun x=>equiv_concat_r p (tr x)).

(** Two lifts covering homotopic projections differ by a single
    translation, since their common domain is two-connected. *)
Definition calibrate_phase (X:pType) (conn:IsConnected 2 X)
  (f g:X -> hfiber (@tr 2 (Sphere@{Set} 2)) (point K))
  (over:forall x,(f x).1=(g x).1) :
  {v:loops K & forall x, shift_phase (phase_center v (point K)) (f x)=g x}.
Proof.
  pose (l:=fun x=>(f x).2^ @ (ap tr (over x) @ (g x).2)).
  exists (l (point X)).
  assert (one:IsConnected (Tr 1) X) by exact (@isconnected_pred 1 _ conn).
  assert (h:forall x,l x=l (point X)).
  { refine (conn_point_elim 0 (A:=X) (fun x=>l x=l (point X)) 1). }
  intro x. refine (path_sigma _ (shift_phase (phase_center (l (point X)) (point K)) (f x)) (g x) (over x) _).
  change (transport (fun z:Sphere@{Set} 2 => tr z=point K) (over x)
    ((f x).2 @ phase_center (l (point X)) (point K))=(g x).2).
  rewrite phase_center_at_origin, <- (h x), transport_paths_Fl.
  unfold l. rewrite concat_p_Vp, concat_V_pp. reflexivity.
Defined.
End Translation.

Local Opaque joined_phase pequiv_hopf_total_join equiv_join_sphere.
Section OriginalChart.
Context `{Univalence}.
Universe u. Constraint Set < u.
Let E:=psigma@{Set Set Set} ProjectivePlane.complex_hopf@{u Set Set Set}.
Let J:=pjoin circle circle.
Let to_join:=ltac:(let q:=type of (@joined_phase_preserves_projection H) in
  lazymatch q with forall z, _ = (proj1 ((equiv_inv (f:=?f)) z)) => exact f
  | forall z, _ = (proj1 (?g z)) => let t:=eval cbv beta in g in idtac t; fail 1
  end).
Let dc:=QuaternionicMaximalTorus.QuaternionicMaximalTorus.double_cover@{u Set Set Set Set Set Set Set Set Set Set}.
Local Instance E_connected : IsConnected 2 E :=
  isconnected_equiv' 2 (Sphere 3) ProjectivePlane.complex_total_sphere^-1 (isconnected_sn 1).
Let cq:=conn_point_elim 1 (A:=E) (fun z=>@tr 2 (Sphere@{Set} 2) z.1=point K) 1.
Let lift_sphere (z:E) : hfiber (@tr 2 (Sphere@{Set} 2)) (point K):=(z.1;cq z).

Let historical : pfiber (@ptr 2 real_projective_plane@{u Set Set Set Set Set Set Set Set Set Set}) <~>* psphere@{Set} 3 :=
  projective_plane_connected_cover.
Let realization := ltac:(let t:=eval cbv beta zeta delta [historical projective_plane_connected_cover] in historical in
  lazymatch t with (?a o*E _)=>exact a end).
Let old_lift : E <~>* pfiber (@ptr 2 real_projective_plane).
Proof.
  let t:=eval cbv beta zeta delta [historical projective_plane_connected_cover] in
      historical in
  lazymatch t with (_ o*E ?e^-1*)=>exact e end.
Defined.

Let dc_chart (k:K) := cover2_equiv dc
  (fun y=>@istrunc_succ 0 _ (QuaternionicMaximalTorus.QuaternionicMaximalTorus.double_cover_set_fibers y)) k.

Let cqr (z:E) := (old_lift z).2.
Local Opaque conn_point_elim_comp conn_point_elim.
Let old_zero : cqr (point E)=1.
Proof.
  let z:=eval hnf in (point_eq old_lift) in
  lazymatch z with
    | match ?p with _ => _ end => exact p
    | @ap _ _ _ _ _ ?p => exact p
    | _ => idtac z; fail 1
  end.
Defined.

Let lift_paths_agree (z:E) : ap (Trunc_functor 2 dc) (cq z) = cqr z.
Proof.
  pose (P:=fun w:E=>ap (Trunc_functor 2 dc) (cq w)=cqr w).
  assert (a:P (point E)).
  { exact (ap (ap (Trunc_functor 2 dc)) (@conn_point_elim_comp _ 1 E E_connected
    (fun w=>@tr 2 (Sphere@{Set} 2) w.1=point K) _ 1) @ old_zero^). }
  pose (c:=@isconnected_paths _ 1 E E_connected (point E) z).
  refine (@Trunc_rec 1 _ (P z) _ (fun p=>transport P p a) (@center _ c)).
Defined.
Let lifts_agree (z:E) : dc_chart (point K) (lift_sphere z) = old_lift z.
Proof. apply (ap (fun p=>(dc z.1;p))). exact (lift_paths_agree z). Defined.

Let coord (u:E) := functor_join phase_coordinate phase_coordinate (to_join u).
Let north_placement := fun u:E => joined_phase (point K) (coord u).

Let calibration : {v:loops K &
  forall u:E, shift_phase (phase_center v (point K)) (north_placement u)=lift_sphere u}.
Proof.
  apply (calibrate_phase E E_connected north_placement lift_sphere).
  intro u. pose (z:=joined_phase_preserves_projection (to_join u)).
  exact (z @ ap pr1 (eissect to_join u)).
Defined.

(** An equivalence over the entire torus classifying space. *)
Let raw_chart (k:K) :=
 dc_chart k oE shift_phase (phase_center calibration.1 k) oE joined_phase k.

Definition torus_join_chart := raw_chart.
Local Opaque phase_center phase_coordinate.
(** Its restriction gives the original sphere chart of the orbit construction. *)
Definition torus_join_at_origin (u:E) :=
  ap realization (ap old_lift^-1 (ap (dc_chart (point K)) (calibration.2 u) @ lifts_agree u)
    @ eissect old_lift u).
End OriginalChart.
