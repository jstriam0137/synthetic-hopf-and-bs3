From HoTT Require Import Basics Types Pointed HFiber Colimits.Pushout.
From HoTT.Homotopy Require Import HSpace Hopf Suspension Cofiber.
From HoTT.Spaces Require Import Spheres.
Require HopfPlaneClutching HopfStage DeloopedCoherence.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.

Section Clutching.
  Context `{Univalence} {A B : pType} `{IsHSpace A} `{forall a : A, IsEquiv (a *.)}.
  Context (e : A <~>* loops B).
  Let P := hopf_construction A.
  Let h := HopfPlaneClutching.HopfPlaneClutching.classifier e.

  Local Definition natural {X : Type} (D E : X -> Type)
    (f : forall z, D z -> E z) {z w : X} (r : z = w) (x : D z) :
    transport E r (f z x) = f w (transport D r x).
  Proof. destruct r. reflexivity. Defined.

  (** A nullhomotopy gives functions on both poles. The unit laws determine
      them up to one common translation, which cancels from the product. *)
  Definition product_from_attaching_null
    (N : forall z : sig P, point B = h z.1) :
    forall a x : A, e (a*x) = e a @ e x.
  Proof.
    pose (q := fun b (x : P b) => N (b;x)).
    pose (n := q North : A -> loops B). pose (s := q South : A -> loops B).
    assert (cl : forall a x : A, s (a*x) = n x @ (e a)^).
    { intros a x.
      refine ((ap s (transport_hopf_construction a x))^ @
        (natural P (fun b => point B = h b) q (merid a) x)^ @ _).
      refine (HopfPlaneClutching.HopfPlaneClutching.along_path e (merid a) (n x) @ _).
      apply (whiskerL (n x)). unfold h, HopfPlaneClutching.HopfPlaneClutching.classifier.
      exact (@Susp_rec_beta_merid A B (point B) (point B) (fun a : A => (e a)^) a). }
    assert (south : forall a, s a = n (point A) @ (e a)^).
    { intro a. exact ((ap s (right_identity a))^ @ cl a (point A)). }
    assert (north : forall x, s x = n x).
    { intro x. exact ((ap s (left_identity x))^ @ cl (point A) x
        @ ap (fun v => n x @ v^) (point_eq e) @ concat_p1 _). }
    intros a x. apply (equiv_inj (equiv_path_inverse _ _)).
    refine (_ @ (inv_pp _ _)^).
    apply (cancelL (n (point A))).
    exact ((south _)^ @ cl a x @ whiskerR ((north x)^ @ south x) (e a)^
      @ concat_pp_p _ _ _).
  Defined.

  Definition product_from_fiber_maps
    (k : forall b, P b -> (point B = h b)) :
    forall a x : A, e (a*x) = e a @ e x :=
    product_from_attaching_null (fun z => k z.1 z.2).

  Definition attaching_null_from_product
    (p : forall a x : A, e (a*x) = e a @ e x)
    (z : sig P) : point B = h z.1 :=
    HopfPlaneClutching.HopfPlaneClutching.clutch e p z.1 z.2.
  Let projection := @pr1 (psusp A) P.
  Definition extension_over_hopf_plane :=
    {k : Cofiber projection -> B & forall b, k (cofib projection b) = h b}.

  Definition product_from_plane_extension (extension : extension_over_hopf_plane) :
    forall a x : A, e (a*x) = e a @ e x.
  Proof.
    destruct extension as [k over].
    pose (z0 := (North; point A) : sig P).
    pose (at_apex := (over North)^ @ ap k (cfglue projection z0)).
    apply product_from_attaching_null. intro z.
    exact (at_apex @ (ap k (cfglue projection z))^ @ over z.1).
  Defined.

  Definition plane_extension_from_product
    (p : forall a x : A, e (a*x) = e a @ e x) : extension_over_hopf_plane.
  Proof.
    assert (edge : forall z : sig P, h (projection z) = point B).
    { intro z. symmetry. exact (attaching_null_from_product p z). }
    exists (@Pushout_rec _ _ _ projection (const_tt (sig P)) B h
      (fun _ => point B) edge).
    intro b. reflexivity.
  Defined.
End Clutching.

(** The attaching map is the projection of the original Cayley–Dickson
    quaternionic Hopf family, expressed on its seven-sphere total space. *)
Definition cd_attaching_composite `{Univalence} {B:pType} (e:psphere 3 <~>* loops B)
  : psphere 7 -> B :=
  HopfPlaneClutching.HopfPlaneClutching.classifier e o pr1 o
    HopfStage.quaternionic_hopf_total^-1.

Definition cd_attaching_criterion `{Univalence} {B:pType} (e:psphere 3 <~>* loops B) :
  (forall z : psphere 7, point B = cd_attaching_composite e z) <->
  (forall a x : psphere 3,
    @hspace_op _ HopfStage.sphere3_hspace a x = DeloopedCoherence.DeloopedCoherence.multiply e a x).
Proof.
  split.
  - intros N. assert (p : forall z : sig HopfStage.quaternionic_hopf,
        point B = HopfPlaneClutching.HopfPlaneClutching.classifier e z.1).
    { intro z. exact (N (HopfStage.quaternionic_hopf_total z)
        @ ap (HopfPlaneClutching.HopfPlaneClutching.classifier e o pr1)
          (eissect HopfStage.quaternionic_hopf_total z)). }
    intros a x. apply (equiv_inj e).
    exact (product_from_attaching_null e p a x @ (DeloopedCoherence.DeloopedCoherence.preserves e a x)^).
  - intros h z. exact (attaching_null_from_product e (fun a x =>
      ap e (h a x) @ DeloopedCoherence.DeloopedCoherence.preserves e a x)
      (HopfStage.quaternionic_hopf_total^-1 z)).
Defined.
