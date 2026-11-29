From HoTT Require Import Basics Types Pointed HFiber Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.WildCat Require Import Core Equiv.
From HoTT.Spaces Require Import Nat.Core Circle Spheres.
From HoTT.Universes Require Import BAut.
Require Import HopfSpinLift SpinAxis QuaternionicCircleBundle WindingClutch PlaneMonodromy.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** A positive-weight complex coordinate over k is a path from the
    origin to k. A negative-weight coordinate is a path back. These
    are the two circle actions classified by K = Tr₂ S². *)
Definition phase (k : spin_coeff) := point spin_coeff = k.
Definition inverse_phase (k : spin_coeff) := k = point spin_coeff.
Definition left_axial (k : spin_coeff) := Join (phase k) (phase k).
Definition inverse_right_axial (k : spin_coeff) := Join (inverse_phase k) (phase k).

Definition equatorial_minus_one `{Univalence} : loops spin_coeff :=
  PlaneMonodromy.suspension_unit2 (psphere 1) South.

(** Quaternion conjugation in the two complex coordinates sends (z,w)
    to (conjugate z,-w). It is defined over the whole classifying
    space, so it intertwines transport along every path simultaneously. *)
Definition axial_conjugate `{Univalence} (k : spin_coeff) :
  left_axial k <~> inverse_right_axial k :=
  equiv_functor_join (equiv_path_inverse _ _) (equiv_concat_l equatorial_minus_one k).

Definition axial_conjugate_transport `{Univalence} {k l : spin_coeff} (p : k=l) (x : left_axial k) :
  transport inverse_right_axial p (axial_conjugate k x) =
  axial_conjugate l (transport left_axial p x).
Proof. destruct p. reflexivity. Defined.

Definition axial_conjugate_quotient `{Univalence} {B : Type} (chi : B -> spin_coeff) :
  {b : B & left_axial (chi b)} <~> {b : B & inverse_right_axial (chi b)} :=
  equiv_functor_sigma_id (fun b => axial_conjugate (chi b)).

Local Definition path_family_transport `{Univalence} {A : Type} (P : A -> Type)
  {x y : A} (q : x=y) : path_universe_uncurried (equiv_transport P q) = ap P q.
Proof. destruct q. apply path_universe_1. Defined.

(** Flatten the fiber of truncation over the two suspension poles.
    Since each path between the truncated poles is uniquely a meridian
    of the equator, its two pole fibers have their join as total space. *)
Definition axial_hopf_fiber `{Univalence} (k : spin_coeff) :
  hfiber (@tr 2 (Sphere 2)) k <~> left_axial k.
Proof.
  pose (A := Sphere 1).
  pose (P := fun x : Susp A => @tr 2 (Sphere 2) x = k).
  pose (D := podescent_fam (f:=const_tt A) (g:=const_tt A) P).
  assert (h : fam_podescent D == P).
  { snapply Susp_ind_FlFr. 1,2: reflexivity.
    intro x. apply equiv_p1_1q. unfold fam_podescent.
    refine (@Pushout_rec_beta_pglue A Unit Unit (const_tt A) (const_tt A) Type
      (pod_faml D) (pod_famr D) (fun u => path_universe_uncurried (pod_e D u)) x @ _).
    exact (path_family_transport P (merid x)). }
  pose (a := axis_equator_at_pole A (tr idpath)).
  pose (edge := equiv_sigma_prod0 (P North) (P South) oE
    equiv_functor_sigma_id (fun q : P North =>
      equiv_concat_r q (@tr 2 (Sphere 2) South) oE equiv_path_inverse _ _ oE a) oE
    equiv_sigma_symm0 A (P North)).
  pose (l := equiv_contr_sigma (pod_faml D)).
  pose (r := equiv_contr_sigma (pod_famr D)).
  refine (equiv_functor_join equiv_idmap (equiv_concat_l (axis_meridian A North) k) oE
    _ oE equiv_pod_flatten D oE equiv_functor_sigma_id (fun x => equiv_path _ _ (h x)^)).
  refine (equiv_pushout edge l r _ _).
  - intros [x q]. reflexivity.
  - intros [x q]. exact (transport_paths_Fl (merid x) q).
Defined.

(** The subgroup at weight m is the fiber of multiplication by m on K.
    Its two axial actions are obtained by pulling back the corresponding
    circle actions. *)
Definition axial_weight (m : nat) : spin_coeff -> spin_coeff :=
  Trunc_functor 2 (functor_susp (WindingClutch.wind_sphere m)).
Definition axial_weight_kernel (m : nat) :=
  {k : spin_coeff & point spin_coeff = axial_weight m k}.

Local Definition reassociate_hopf_weight (m : nat) :
  {x : Sphere 2 & point spin_coeff = axial_weight m (tr x)}
    <~> {t : axial_weight_kernel m & hfiber (@tr 2 (Sphere 2)) t.1}.
Proof.
  pose (P := fun k : spin_coeff => point spin_coeff = axial_weight m k).
  pose (F := hfiber (@tr 2 (Sphere 2))).
  refine (equiv_sigma_assoc P (fun z => F z.1) oE
    equiv_functor_sigma_id (fun k => equiv_sigma_symm0 (F k) (P k)) oE
    (equiv_sigma_assoc F (fun z => P z.1))^-1 oE _).
  exact (equiv_functor_sigma_pb (Q:=fun z : sig F => P z.1)
    (equiv_fibration_replacement (@tr 2 (Sphere 2)))).
Defined.

Definition winding_cyclic_left `{Univalence} (n : nat) :
  axis_winding_pullback n <~> {t : axial_weight_kernel (n+n)%nat & left_axial t.1} :=
  equiv_functor_sigma_id (fun t => axial_hopf_fiber t.1) oE
  reassociate_hopf_weight (n+n)%nat oE equiv_functor_sigma_id (winding_circle_classification n).

Definition winding_cyclic_right `{Univalence} (n : nat) :
  axis_winding_pullback n <~> {t : axial_weight_kernel (n+n)%nat & inverse_right_axial t.1} :=
  axial_conjugate_quotient pr1 oE winding_cyclic_left n.

Local Definition axial_pweight m : spin_coeff ->* spin_coeff := Build_pMap (axial_weight m) 1.
Definition axial_pkernel m := pfiber (axial_pweight m).
Local Definition axial_kernel_paths m : axial_weight_kernel m <~> axial_pkernel m :=
  equiv_functor_sigma_id (fun _ => equiv_path_inverse _ _).

Local Definition axial_circle_coordinates `{Univalence} : pCircle <~>* loops spin_coeff.
Proof.
  snapply Build_pEquiv'.
  - exact (WindingClutch.equator_coordinates oE equiv_S1_Circle^-1).
  - exact (concat_pV _).
Defined.

Local Definition axial_winding_loops `{Univalence} (m : nat) (z : Circle) :
  axial_circle_coordinates (circle_winding m z) =
  fmap loops (axial_pweight m) (axial_circle_coordinates z).
Proof.
  symmetry. refine (concat_1p _ @ concat_p1 _ @ _).
  change (ap (axial_weight m) (axis_meridian (Sphere 1) (Circle_to_S1 z) @
      (axis_meridian (Sphere 1) North)^) = WindingClutch.equator_loop (Circle_to_S1 (circle_winding m z))).
  rewrite ap_pp, ap_V. unfold axial_weight.
  rewrite !axis_meridian_pole_preserving.
  apply (ap (fun c => WindingClutch.equator_loop (Circle_to_S1 (circle_winding m c)))).
  exact (eisretr equiv_S1_Circle z).
Defined.

Definition axial_kernel_loops `{Univalence} (m : nat) :
  loops (axial_pkernel m) <~> hfiber (circle_winding m) base.
Proof.
  refine (_ oE (pointed_equiv_equiv (pfiber_fmap_loops (axial_pweight m)))^-1).
  symmetry.
  exact (@equiv_functor_hfiber2 _ _ _ _ (circle_winding m) (fmap loops (axial_pweight m))
    (pointed_equiv_equiv axial_circle_coordinates) (pointed_equiv_equiv axial_circle_coordinates)
    (axial_winding_loops m) base (point (loops spin_coeff)) (point_eq axial_circle_coordinates)).
Defined.

Local Definition axial_kernel_connected `{Univalence} (m : nat) : IsConnected (Tr 0) (axial_pkernel m) :=
  @isconnmap_isconnected _ 0 _ _ (@isconnected_pred 0 _ spin_coeff_connected)
    spin_coeff_connected (axial_pweight m) (point spin_coeff).

Definition axial_central_two `{Univalence} : axial_weight_kernel 2 <~> BAut Bool.
Proof.
  refine (_ oE axial_kernel_paths 2).
  apply (HopfSpinLift.delooping_of_two_loops (axial_pkernel 2) (axial_kernel_connected 2)).
  refine (HopfSpinLift.circle_double_fiber oE _ oE axial_kernel_loops 2).
  apply equiv_hfiber_homotopic.
  exact (ap10 (ap (Circle_rec Circle base) (concat_1p loop @@ 1))).
Defined.
