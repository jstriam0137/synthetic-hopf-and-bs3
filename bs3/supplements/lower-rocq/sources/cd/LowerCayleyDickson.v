(** The empty imaginaroid and its signed multiplication on the two poles. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Classes.interfaces Require Import canonical_names.
From HoTT.Homotopy Require Import CayleyDickson HSpace HSpaceS1 Hopf Join Suspension.
From HoTT.Spaces Require Import Spheres.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Local Definition two_poles (P : Sphere 0 -> Type)
  (north : P North) (south : P South) : forall x, P x.
Proof. refine (Susp_ind P north south _). intros []. Defined.

Definition signed_product (x y : Sphere 0) : Sphere 0 :=
  equiv_S0_Bool^-1 (if equiv_S0_Bool x then equiv_S0_Bool y else negb (equiv_S0_Bool y)).

Definition signed_readback (x y : Sphere 0) :
  equiv_S0_Bool (signed_product x y) =
  if equiv_S0_Bool x then equiv_S0_Bool y else negb (equiv_S0_Bool y)
  := eisretr equiv_S0_Bool _.

Definition signed_hspace : IsHSpace (psphere 0).
Proof.
  refine (Build_IsHSpace (psphere 0) signed_product _ _).
  - intro x; induction x using two_poles; reflexivity.
  - intro x; induction x using two_poles; reflexivity.
Defined.

Definition signed_coherence : @IsCoherent (psphere 0) signed_hspace := idpath.
Definition signed_associative : Associative signed_product.
Proof. intros x y z; induction x using two_poles; induction y using two_poles;
       induction z using two_poles; reflexivity. Defined.

Definition empty_imaginaroid : CayleyDicksonImaginaroid Empty.
Proof.
  snapply Build_CayleyDicksonImaginaroid.
  - exact idmap.
  - intros [].
  - exact signed_hspace.
  - intros x y; induction x using two_poles; induction y using two_poles; reflexivity.
  - intro x; induction x using two_poles; reflexivity.
  - intros x y; induction x using two_poles; induction y using two_poles; reflexivity.
Defined.

Definition signed_left_translation (x : Sphere 0) : IsEquiv (signed_product x).
Proof.
  apply (isequiv_adjointify _ (signed_product x)).
  - intro y; induction x using two_poles; induction y using two_poles; reflexivity.
  - intro y; induction x using two_poles; induction y using two_poles; reflexivity.
Defined.

Definition signed_right_translation (y : Sphere 0) : IsEquiv (fun x => signed_product x y).
Proof.
  apply (isequiv_adjointify _ (fun x => signed_product x y)).
  - intro x; induction x using two_poles; induction y using two_poles; reflexivity.
  - intro x; induction x using two_poles; induction y using two_poles; reflexivity.
Defined.

(** The actual Cayley-Dickson operation on the join of the two pole spheres. *)
Definition doubled_signs : IsHSpace (pjoin (psphere 0) (psphere 0))
  := @hspace_cdi_susp_assoc Empty empty_imaginaroid signed_associative.

Definition sign_join_circle : pjoin (psphere 0) (psphere 0) <~>* psphere 1.
Proof. snapply Build_pEquiv'; [exact (equiv_join_sphere 1 1)|reflexivity]. Defined.

Definition doubled_circle : IsHSpace (psphere 1) :=
  @ishspace_equiv_hspace _ _ doubled_signs sign_join_circle^-1*.

Definition circle_join_sphere : pjoin (psphere 1) (psphere 1) <~>* psphere 3.
Proof. snapply Build_pEquiv'; [exact (equiv_join_sphere 2 2)|reflexivity]. Defined.

Section HopfFamilies.
  Context `{Univalence}.

  Definition real_family : pFam (psphere 1) :=
    @hopf_construction _ (psphere 0) signed_hspace signed_left_translation.
  Definition real_total : psigma real_family <~>* psphere 1 :=
    sign_join_circle o*E @pequiv_hopf_total_join _ (psphere 0) signed_hspace
                           signed_left_translation signed_right_translation.
  Local Definition real_forget : psigma real_family ->* psphere 1 := Build_pMap pr1 1.
  Definition real_projection : psphere 1 ->* psphere 1 := real_forget o* real_total^-1*.
  Definition real_fiber : pfiber real_projection <~>* psphere 0.
  Proof.
    refine (_ o*E @pequiv_pfiber _ _ _ _ real_projection real_forget real_total^-1*
                   pequiv_pmap_idmap (pmap_postcompose_idmap _)).
    snapply Build_pEquiv'; [exact (hfiber_fibration North real_family)^-1%equiv|reflexivity].
  Defined.
  Definition real_meridian (x y : Sphere 0)
    : transport real_family (merid x) y = signed_product x y
    := @transport_hopf_construction _ _ signed_hspace signed_left_translation x y.

  Local Definition circle_left := @isequiv_hspace_left_op _ (psphere 1) doubled_circle _.
  Local Definition circle_right := @isequiv_hspace_right_op _ (psphere 1) doubled_circle _.
  Definition circle_family : pFam (psphere 2) :=
    @hopf_construction _ (psphere 1) doubled_circle circle_left.
  Definition circle_meridian (x y : Sphere 1)
    : transport circle_family (merid x) y = @hspace_op _ doubled_circle x y
    := @transport_hopf_construction _ _ doubled_circle circle_left x y.
  Definition circle_total : psigma circle_family <~>* psphere 3 :=
    circle_join_sphere o*E @pequiv_hopf_total_join _ (psphere 1) doubled_circle circle_left circle_right.
  Local Definition circle_forget : psigma circle_family ->* psphere 2 := Build_pMap pr1 1.
  Definition circle_projection : psphere 3 ->* psphere 2 := circle_forget o* circle_total^-1*.
  Definition circle_fiber : pfiber circle_projection <~>* psphere 1.
  Proof.
    refine (_ o*E @pequiv_pfiber _ _ _ _ circle_projection circle_forget circle_total^-1*
                   pequiv_pmap_idmap (pmap_postcompose_idmap _)).
    snapply Build_pEquiv'; [exact (hfiber_fibration North circle_family)^-1%equiv|reflexivity].
  Defined.
End HopfFamilies.
