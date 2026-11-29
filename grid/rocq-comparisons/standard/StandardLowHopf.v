(** Compare the published real and complex operations with the sign group and the Coq-HoTT circle multiplication. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Truncations
  Homotopy.Suspension Homotopy.Hopf Homotopy.HSpace.Core Homotopy.HSpace.Coherent
  Homotopy.HSpace.Moduli Homotopy.HSpaceS1.
From SyntheticHopf Require Import Homotopy.SphericalNormalization Homotopy.SphericalHopfData
  Homotopy.SphericalHopf Algebra.FiniteAlgebra Spheres.SignControl Spheres.Hopf.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope trunc_scope.

(** The wedge-to-product eliminator gives both axis computations. These identify the specified unit homotopies in the moduli type of H-spaces. *)
Definition path_hspace_connected_one_type `{Univalence} {X : pType}
  `{!IsConnected 0 X} `{!IsTrunc 1 X}
  (M N : IsHSpace X) (c : @IsCoherent X M) (d : @IsCoherent X N) : M = N.
Proof.
  apply (equiv_path_ishspace M N).
  destruct M as [m l r], N as [n l' r'].
  change (l (point X) = r (point X)) in c.
  change (l' (point X) = r' (point X)) in d.
  pose (left := fun y => l y @ (l' y)^).
  pose (right := fun x => r x @ (r' x)^).
  assert (v : left (point X) = right (point X)).
  { exact (ap011 (fun p q => p @ q^) c d). }
  pose (comparison := isconn_wedge_incl (m := -1) (n := -1)
    (point X) (point X) (fun x y => m x y = n x y) left right v).
  exists comparison.1.
  split.
  - intro y. rewrite (comparison.2.1 y). unfold left. hott_simpl.
  - intro x. rewrite (comparison.2.2.1 x). unfold right. hott_simpl.
Defined.

Local Definition s0_poles (x : Sphere 0) (h : x <> South) : x = North.
Proof.
  revert h. revert x. snapply Susp_ind.
  - intros _. reflexivity.
  - intro h. exact (Empty_rec (h idpath)).
  - intros [].
Defined.

Local Definition sign_unique `{Univalence} (M : IsHSpace (psphere 0))
  (left : forall x, IsEquiv (@hspace_op (psphere 0) M x)) : M = SignControl.real_hspace.
Proof.
  apply (equiv_path_ishspace M SignControl.real_hspace).
  destruct M as [m l r].
  assert (negative_square : m South South = North).
  { apply s0_poles. intro h.
    assert (k : @South Empty = North).
    { exact (equiv_inj (Build_Equiv _ _ (m South) (left South)) (h @ (r South)^)). }
    exact (false_ne_true (ap equiv_S0_Bool k)). }
  assert (table : forall x y : Sphere 0, m x y = SignControl.real_product x y).
  { snapply Susp_ind.
    - intro y. exact (l y @ (@hspace_left_identity _ SignControl.real_hspace y)^).
    - snapply Susp_ind.
      + exact (r South).
      + exact negative_square.
      + intros [].
    - intros []. }
  exists table. split; intro x; apply path_ishprop.
Defined.

(** A path of H-spaces gives a path of the assembled Hopf data, including its map from the fixed total sphere. *)
Definition path_spherical_hopf `{Univalence} (n : nat) {M N : IsHSpace (psphere n)}
  (p : M = N) (l : forall x, IsEquiv (@hspace_op (psphere n) M x))
  (r : forall y, IsEquiv (fun x => @hspace_op (psphere n) M x y))
  (l' : forall x, IsEquiv (@hspace_op (psphere n) N x))
  (r' : forall y, IsEquiv (fun x => @hspace_op (psphere n) N x y))
  : spherical_hopf_from_translations n M l r = spherical_hopf_from_translations n N l' r'.
Proof.
  destruct p. destruct (path_ishprop l l'), (path_ishprop r r'). reflexivity.
Defined.

Definition real_sign_hspace `{Univalence} : Hopf.real_hspace = SignControl.real_hspace.
Proof.
  apply sign_unique. apply spherical_normalized_left.
Defined.

Definition complex_circle_hspace `{Univalence} : Hopf.complex_hspace = hspace_s1
  := path_hspace_connected_one_type Hopf.complex_hspace hspace_s1
       (sphere_unit_coherence ComplexAlgebra) iscoherent_s1.

Local Definition path_coherent_one_type {X : pType} `{!IsTrunc 1 X} {M N : IsHSpace X}
  (p : M = N) (c : @IsCoherent X M) (d : @IsCoherent X N)
  : Build_IsCohHSpace X M c = Build_IsCohHSpace X N d.
Proof.
  destruct p. apply ap. unfold IsCoherent. apply path_ishprop.
Defined.

Definition real_sign_coherence : @IsCoherent (psphere 0) SignControl.real_hspace.
Proof. unfold IsCoherent. apply path_ishprop. Defined.

Definition real_sign_coherent_hspace `{Univalence}
  : Build_IsCohHSpace _ Hopf.real_hspace (sphere_unit_coherence RealAlgebra)
    = Build_IsCohHSpace _ SignControl.real_hspace real_sign_coherence
  := path_coherent_one_type real_sign_hspace _ _.

Definition complex_standard_coherent_hspace `{Univalence}
  : Build_IsCohHSpace _ Hopf.complex_hspace (sphere_unit_coherence ComplexAlgebra) = iscohhspace_s1
  := path_coherent_one_type complex_circle_hspace _ _.

Definition standard_circle_hopf `{Univalence} : SphericalHopfData 1
  := spherical_hopf_from_translations 1 hspace_s1
       (@isequiv_hspace_left_op _ (psphere 1) hspace_s1 _)
       (@isequiv_hspace_right_op _ (psphere 1) hspace_s1 _).

Definition real_sign_hopf `{Univalence} : Hopf.real_hopf = SignControl.real_hopf
  := path_spherical_hopf 0 real_sign_hspace _ _ _ _.

Definition complex_standard_hopf `{Univalence} : Hopf.complex_hopf = standard_circle_hopf
  := path_spherical_hopf 1 complex_circle_hspace _ _ _ _.

Definition real_sign_projection `{Univalence} : Hopf.real_projection = SignControl.real_projection
  := ap (@spherical_projection 0) real_sign_hopf.

Definition complex_standard_projection `{Univalence}
  : Hopf.complex_projection = spherical_projection standard_circle_hopf
  := ap (@spherical_projection 1) complex_standard_hopf.

Definition standard_circle_family `{Univalence}
  : spherical_family standard_circle_hopf = hopf_construction (psphere 1) := idpath.

(** Transport around two meridians can be read in the two specified charts without choosing paths from arbitrary base points to a pole. *)
Definition meridian_loop_exchange {n : nat} (T : SphericalHopfData n) (a b y z : Sphere n)
  (p : @hspace_op (psphere n) (spherical_product T) a y = @hspace_op (psphere n) (spherical_product T) b z)
  : transport (spherical_family T) (merid a @ (merid b)^) (spherical_north_chart T y) = spherical_north_chart T z.
Proof.
  refine (transport_pp _ _ _ _ @ _).
  apply (equiv_inj (equiv_transport (spherical_family T) (merid b))).
  exact (transport_pV _ _ _ @ spherical_meridian T a y @ ap (spherical_south_chart T) p @ (spherical_meridian T b z)^).
Defined.

Definition real_loop_exchanges_signs `{Univalence} (b : Bool)
  : transport (spherical_family Hopf.real_hopf) (merid North @ (merid South)^)
      (spherical_north_chart Hopf.real_hopf (Bool_to_S0 b))
      = spherical_north_chart Hopf.real_hopf (Bool_to_S0 (negb b)).
Proof.
  rewrite real_sign_hopf.
  refine (@meridian_loop_exchange 0 SignControl.real_hopf North South (Bool_to_S0 b) (Bool_to_S0 (negb b)) _).
  destruct b; reflexivity.
Defined.

