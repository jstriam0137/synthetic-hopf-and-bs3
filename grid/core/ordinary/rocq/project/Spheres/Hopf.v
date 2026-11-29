(** One signed arithmetic operation and one normalized Hopf assembly for
    the four real normed division algebra dimensions. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Spaces.Spheres
  Homotopy.Suspension Homotopy.HSpace.Core Homotopy.HSpace.Coherent.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Carriers.CollageCoordinates Carriers.CollageOperation
  Carriers.CollageRealDivision Homotopy.SphericalNormalization Homotopy.SphericalCoherence
  Homotopy.SphericalEndpoint Homotopy.SphericalHopfData.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Section Family.
  Context `{Univalence}.
  Definition finite_multiplication (a : HopfAlgebra) (x y : Sphere@{Set} (algebra_dimension a)) :=
    finite_collage_value a (x,y).
  Definition isequiv_finite_left_translation (a : HopfAlgebra) : forall x, IsEquiv (finite_multiplication a x).
  Proof.
    destruct a.
    - exact collage_real_left.
    - exact (collage_positive_left ComplexAlgebra 0 idpath).
    - exact (collage_positive_left QuaternionAlgebra 2 idpath).
    - exact (collage_positive_left OctonionAlgebra 6 idpath).
  Defined.
  Definition isequiv_finite_right_translation (a : HopfAlgebra) : forall y, IsEquiv (fun x => finite_multiplication a x y).
  Proof.
    destruct a.
    - exact collage_real_right.
    - exact (collage_positive_right ComplexAlgebra 0 idpath).
    - exact (collage_positive_right QuaternionAlgebra 2 idpath).
    - exact (collage_positive_right OctonionAlgebra 6 idpath).
  Defined.
  Context (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Definition sphere_hspace : IsHSpace (psphere@{Set} d) :=
    spherical_normalized_hspace d (finite_multiplication a) (isequiv_finite_left_translation a) (isequiv_finite_right_translation a).
  Definition sphere_hopf : SphericalHopfData d :=
    spherical_hopf_from_raw_translations d (finite_multiplication a) (isequiv_finite_left_translation a) (isequiv_finite_right_translation a).
  Definition sphere_hopf_product : spherical_product sphere_hopf = sphere_hspace := idpath.
  Definition sphere_multiplication : Sphere@{Set} d -> Sphere@{Set} d -> Sphere@{Set} d := @hspace_op (psphere@{Set} d) sphere_hspace.
  Definition sphere_unit : Sphere@{Set} d := point (psphere@{Set} d).
  Definition sphere_left_identity : forall x, sphere_multiplication sphere_unit x = x := @hspace_left_identity _ sphere_hspace.
  Definition sphere_right_identity : forall x, sphere_multiplication x sphere_unit = x := @hspace_right_identity _ sphere_hspace.
  Definition sphere_unit_coherence : @IsCoherent (psphere@{Set} d) sphere_hspace :=
    spherical_normalized_coherence d (finite_multiplication a) (isequiv_finite_left_translation a) (isequiv_finite_right_translation a).
  Definition hopf_family : Sphere@{Set} (S d) -> Type := spherical_family sphere_hopf.
  Definition equiv_hopf_total_sphere : {z : Sphere@{Set} (S d) & hopf_family z} <~> Sphere@{Set} (hopf_total_dimension d) :=
    spherical_total sphere_hopf.
  Definition hopf_projection : Sphere@{Set} (hopf_total_dimension d) -> Sphere@{Set} (S d) :=
    spherical_projection sphere_hopf.
  Definition hopf_projection_total u : hopf_projection (equiv_hopf_total_sphere u) = u.1 := spherical_projection_total sphere_hopf u.
  Definition equiv_hopf_north : Sphere@{Set} d <~> hopf_family North := spherical_north_chart sphere_hopf.
  Definition equiv_hopf_south : Sphere@{Set} d <~> hopf_family South := spherical_south_chart sphere_hopf.
  Definition hopf_meridian (x y : Sphere@{Set} d) :
    transport hopf_family (merid x) (equiv_hopf_north y) = equiv_hopf_south (sphere_multiplication x y) := spherical_meridian sphere_hopf x y.
  Definition equiv_hopf_fiber z : hfiber hopf_projection z <~> hopf_family z := spherical_fiber_chart sphere_hopf z.
  Definition equiv_hopf_fiber_north : hfiber hopf_projection North <~> Sphere@{Set} d := equiv_hopf_north^-1%equiv oE equiv_hopf_fiber North.
  Definition equiv_hopf_fiber_south : hfiber hopf_projection South <~> Sphere@{Set} d := equiv_hopf_south^-1%equiv oE equiv_hopf_fiber South.
  Definition merely_spherical_hopf_fibers z : merely (hfiber hopf_projection z <~> Sphere@{Set} d) := spherical_fibers_merely sphere_hopf z.
End Family.
Definition real_hopf `{Univalence} : SphericalHopfData 0 := sphere_hopf RealAlgebra.
Definition real_hspace `{Univalence} : IsHSpace (psphere@{Set} 0) := sphere_hspace RealAlgebra.
Definition real_projection `{Univalence} : Sphere@{Set} 1 -> Sphere@{Set} 1 := hopf_projection RealAlgebra.
Definition complex_hopf `{Univalence} : SphericalHopfData 1 := sphere_hopf ComplexAlgebra.
Definition complex_hspace `{Univalence} : IsHSpace (psphere@{Set} 1) := sphere_hspace ComplexAlgebra.
Definition complex_projection `{Univalence} : Sphere@{Set} 3 -> Sphere@{Set} 2 := hopf_projection ComplexAlgebra.
Definition quaternionic_hopf `{Univalence} : SphericalHopfData 3 := sphere_hopf QuaternionAlgebra.
Definition quaternionic_hspace `{Univalence} : IsHSpace (psphere@{Set} 3) := sphere_hspace QuaternionAlgebra.
Definition quaternionic_projection `{Univalence} : Sphere@{Set} 7 -> Sphere@{Set} 4 := hopf_projection QuaternionAlgebra.
Definition octonionic_hopf `{Univalence} : SphericalHopfData 7 := sphere_hopf OctonionAlgebra.
Definition octonionic_hspace `{Univalence} : IsHSpace (psphere@{Set} 7) := sphere_hspace OctonionAlgebra.
Definition octonionic_projection `{Univalence} : Sphere@{Set} 15 -> Sphere@{Set} 8 := hopf_projection OctonionAlgebra.
