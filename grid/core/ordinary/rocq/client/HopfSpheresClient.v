(** External client of the common ordinary four-row construction. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Spaces.Spheres
  Homotopy.Suspension Homotopy.HSpace.Core Homotopy.HSpace.Coherent.
From SyntheticHopf Require Import Spheres.Hopf Algebra.FiniteAlgebra Homotopy.SphericalHopfData.
Unset Allow StrictProp.
Local Open Scope path_scope.
Module RealRow.
  Section Row.
  Context `{Univalence}.
  Definition hspace : IsHSpace (psphere@{Set} 0) := real_hspace.
  Definition multiply : Sphere@{Set} 0 -> Sphere@{Set} 0 -> Sphere@{Set} 0 := sphere_multiplication RealAlgebra.
  Definition unit : Sphere@{Set} 0 := sphere_unit RealAlgebra.
  Definition left_unit x : multiply unit x = x := sphere_left_identity RealAlgebra x.
  Definition right_unit x : multiply x unit = x := sphere_right_identity RealAlgebra x.
  Definition coherent : @IsCoherent (psphere@{Set} 0) hspace := sphere_unit_coherence RealAlgebra.
  Definition left_division x := isequiv_finite_left_translation RealAlgebra x.
  Definition right_division y := isequiv_finite_right_translation RealAlgebra y.
  Definition projection : Sphere@{Set} 1 -> Sphere@{Set} 1 := real_projection.
  Definition family : Sphere@{Set} 1 -> Type := hopf_family RealAlgebra.
  Definition total : {z : Sphere@{Set} 1 & family z} <~> Sphere@{Set} 1 := equiv_hopf_total_sphere RealAlgebra.
  Definition compatibility u : projection (total u) = u.1 := hopf_projection_total RealAlgebra u.
  Definition north_chart : Sphere@{Set} 0 <~> family North := equiv_hopf_north RealAlgebra.
  Definition south_chart : Sphere@{Set} 0 <~> family South := equiv_hopf_south RealAlgebra.
  Definition clutch x y : transport family (merid x) (north_chart y) = south_chart (multiply x y) :=
    hopf_meridian RealAlgebra x y.
  Definition fiber z : hfiber projection z <~> family z := equiv_hopf_fiber RealAlgebra z.
  Definition north_fiber : hfiber projection North <~> Sphere@{Set} 0 := equiv_hopf_fiber_north RealAlgebra.
  Definition south_fiber : hfiber projection South <~> Sphere@{Set} 0 := equiv_hopf_fiber_south RealAlgebra.
  Definition all_fibers z : merely (hfiber projection z <~> Sphere@{Set} 0) := merely_spherical_hopf_fibers RealAlgebra z.
  End Row.
End RealRow.
Module ComplexRow.
  Section Row.
  Context `{Univalence}.
  Definition hspace : IsHSpace (psphere@{Set} 1) := complex_hspace.
  Definition multiply : Sphere@{Set} 1 -> Sphere@{Set} 1 -> Sphere@{Set} 1 := sphere_multiplication ComplexAlgebra.
  Definition unit : Sphere@{Set} 1 := sphere_unit ComplexAlgebra.
  Definition left_unit x : multiply unit x = x := sphere_left_identity ComplexAlgebra x.
  Definition right_unit x : multiply x unit = x := sphere_right_identity ComplexAlgebra x.
  Definition coherent : @IsCoherent (psphere@{Set} 1) hspace := sphere_unit_coherence ComplexAlgebra.
  Definition left_division x := isequiv_finite_left_translation ComplexAlgebra x.
  Definition right_division y := isequiv_finite_right_translation ComplexAlgebra y.
  Definition projection : Sphere@{Set} 3 -> Sphere@{Set} 2 := complex_projection.
  Definition family : Sphere@{Set} 2 -> Type := hopf_family ComplexAlgebra.
  Definition total : {z : Sphere@{Set} 2 & family z} <~> Sphere@{Set} 3 := equiv_hopf_total_sphere ComplexAlgebra.
  Definition compatibility u : projection (total u) = u.1 := hopf_projection_total ComplexAlgebra u.
  Definition north_chart : Sphere@{Set} 1 <~> family North := equiv_hopf_north ComplexAlgebra.
  Definition south_chart : Sphere@{Set} 1 <~> family South := equiv_hopf_south ComplexAlgebra.
  Definition clutch x y : transport family (merid x) (north_chart y) = south_chart (multiply x y) :=
    hopf_meridian ComplexAlgebra x y.
  Definition fiber z : hfiber projection z <~> family z := equiv_hopf_fiber ComplexAlgebra z.
  Definition north_fiber : hfiber projection North <~> Sphere@{Set} 1 := equiv_hopf_fiber_north ComplexAlgebra.
  Definition south_fiber : hfiber projection South <~> Sphere@{Set} 1 := equiv_hopf_fiber_south ComplexAlgebra.
  Definition all_fibers z : merely (hfiber projection z <~> Sphere@{Set} 1) := merely_spherical_hopf_fibers ComplexAlgebra z.
  End Row.
End ComplexRow.
Module QuaternionRow.
  Section Row.
  Context `{Univalence}.
  Definition hspace : IsHSpace (psphere@{Set} 3) := quaternionic_hspace.
  Definition multiply : Sphere@{Set} 3 -> Sphere@{Set} 3 -> Sphere@{Set} 3 := sphere_multiplication QuaternionAlgebra.
  Definition unit : Sphere@{Set} 3 := sphere_unit QuaternionAlgebra.
  Definition left_unit x : multiply unit x = x := sphere_left_identity QuaternionAlgebra x.
  Definition right_unit x : multiply x unit = x := sphere_right_identity QuaternionAlgebra x.
  Definition coherent : @IsCoherent (psphere@{Set} 3) hspace := sphere_unit_coherence QuaternionAlgebra.
  Definition left_division x := isequiv_finite_left_translation QuaternionAlgebra x.
  Definition right_division y := isequiv_finite_right_translation QuaternionAlgebra y.
  Definition projection : Sphere@{Set} 7 -> Sphere@{Set} 4 := quaternionic_projection.
  Definition family : Sphere@{Set} 4 -> Type := hopf_family QuaternionAlgebra.
  Definition total : {z : Sphere@{Set} 4 & family z} <~> Sphere@{Set} 7 := equiv_hopf_total_sphere QuaternionAlgebra.
  Definition compatibility u : projection (total u) = u.1 := hopf_projection_total QuaternionAlgebra u.
  Definition north_chart : Sphere@{Set} 3 <~> family North := equiv_hopf_north QuaternionAlgebra.
  Definition south_chart : Sphere@{Set} 3 <~> family South := equiv_hopf_south QuaternionAlgebra.
  Definition clutch x y : transport family (merid x) (north_chart y) = south_chart (multiply x y) :=
    hopf_meridian QuaternionAlgebra x y.
  Definition fiber z : hfiber projection z <~> family z := equiv_hopf_fiber QuaternionAlgebra z.
  Definition north_fiber : hfiber projection North <~> Sphere@{Set} 3 := equiv_hopf_fiber_north QuaternionAlgebra.
  Definition south_fiber : hfiber projection South <~> Sphere@{Set} 3 := equiv_hopf_fiber_south QuaternionAlgebra.
  Definition all_fibers z : merely (hfiber projection z <~> Sphere@{Set} 3) := merely_spherical_hopf_fibers QuaternionAlgebra z.
  End Row.
End QuaternionRow.
Module OctonionRow.
  Section Row.
  Context `{Univalence}.
  Definition hspace : IsHSpace (psphere@{Set} 7) := octonionic_hspace.
  Definition multiply : Sphere@{Set} 7 -> Sphere@{Set} 7 -> Sphere@{Set} 7 := sphere_multiplication OctonionAlgebra.
  Definition unit : Sphere@{Set} 7 := sphere_unit OctonionAlgebra.
  Definition left_unit x : multiply unit x = x := sphere_left_identity OctonionAlgebra x.
  Definition right_unit x : multiply x unit = x := sphere_right_identity OctonionAlgebra x.
  Definition coherent : @IsCoherent (psphere@{Set} 7) hspace := sphere_unit_coherence OctonionAlgebra.
  Definition left_division x := isequiv_finite_left_translation OctonionAlgebra x.
  Definition right_division y := isequiv_finite_right_translation OctonionAlgebra y.
  Definition projection : Sphere@{Set} 15 -> Sphere@{Set} 8 := octonionic_projection.
  Definition family : Sphere@{Set} 8 -> Type := hopf_family OctonionAlgebra.
  Definition total : {z : Sphere@{Set} 8 & family z} <~> Sphere@{Set} 15 := equiv_hopf_total_sphere OctonionAlgebra.
  Definition compatibility u : projection (total u) = u.1 := hopf_projection_total OctonionAlgebra u.
  Definition north_chart : Sphere@{Set} 7 <~> family North := equiv_hopf_north OctonionAlgebra.
  Definition south_chart : Sphere@{Set} 7 <~> family South := equiv_hopf_south OctonionAlgebra.
  Definition clutch x y : transport family (merid x) (north_chart y) = south_chart (multiply x y) :=
    hopf_meridian OctonionAlgebra x y.
  Definition fiber z : hfiber projection z <~> family z := equiv_hopf_fiber OctonionAlgebra z.
  Definition north_fiber : hfiber projection North <~> Sphere@{Set} 7 := equiv_hopf_fiber_north OctonionAlgebra.
  Definition south_fiber : hfiber projection South <~> Sphere@{Set} 7 := equiv_hopf_fiber_south OctonionAlgebra.
  Definition all_fibers z : merely (hfiber projection z <~> Sphere@{Set} 7) := merely_spherical_hopf_fibers OctonionAlgebra z.
  End Row.
End OctonionRow.
Check @RealRow.total.
Check @RealRow.clutch.
Check @RealRow.all_fibers.
Print Assumptions real_hopf.
Check @ComplexRow.total.
Check @ComplexRow.clutch.
Check @ComplexRow.all_fibers.
Print Assumptions complex_hopf.
Check @QuaternionRow.total.
Check @QuaternionRow.clutch.
Check @QuaternionRow.all_fibers.
Print Assumptions quaternionic_hopf.
Check @OctonionRow.total.
Check @OctonionRow.clutch.
Check @OctonionRow.all_fibers.
Print Assumptions octonionic_hopf.
Check @finite_multiplication.
Print Assumptions finite_multiplication.
Check @isequiv_finite_left_translation.
Print Assumptions isequiv_finite_left_translation.
Check @isequiv_finite_right_translation.
Print Assumptions isequiv_finite_right_translation.
Check @sphere_hspace.
Print Assumptions sphere_hspace.
Check @sphere_unit_coherence.
Print Assumptions sphere_unit_coherence.
Check @hopf_projection.
Print Assumptions hopf_projection.
Check @hopf_meridian.
Print Assumptions hopf_meridian.
Check @merely_spherical_hopf_fibers.
Print Assumptions merely_spherical_hopf_fibers.
