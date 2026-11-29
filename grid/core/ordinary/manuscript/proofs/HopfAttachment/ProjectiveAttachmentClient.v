From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Spaces.Int
  Homotopy.EMSpace Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z
  Colimits.Pushout.
Require Import SyntheticHopf.Spheres.Hopf.
Require Import HopfAttachment.HopfAttachment HopfAttachment.HopfIntegralClasses HopfAttachment.HopfIntegralGroups HopfAttachment.HopfIntegralVanishing.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Section Readback.
  Context `{Univalence}.
  Definition attaching_map : Sphere@{Set} 15 -> Sphere@{Set} 8 := octonionic_projection.
  Definition plane := Pushout (const_tt (Sphere@{Set} 15)) attaching_map.
  Definition bottom : Sphere@{Set} 8 -> plane := bottom8.
  Definition attaches_along (x : Sphere@{Set} 15) : cone_vertex = bottom (attaching_map x) :=
    attaching_path x.
  Definition quotient_by_bottom : Pushout bottom (const_tt (Sphere@{Set} 8)) <~> Sphere@{Set} 16 :=
    relative_top_cell.
  Definition inclusion_connectivity : IsConnMap 14 bottom := bottom_connected.
  Definition whole_integral_classes (n : nat) :
    integral_group n based_attachment <~> Tr 0 (plane -> K(abgroup_Z,n)) :=
    integral_class_equiv n based_attachment.
  Definition group8 : GroupIsomorphism (integral_group 8 based_attachment) abgroup_Z :=
    degree8.
  Definition group0 : GroupIsomorphism (integral_group 0 based_attachment) abgroup_Z :=
    degree0.
  Definition group16 : GroupIsomorphism (integral_group 16 based_attachment) abgroup_Z :=
    degree16.
  Definition class8 : integral_group 8 based_attachment := u.
  Definition class16 : integral_group 16 based_attachment := v.
  Definition all_multiples8 : IsEquiv (fun z : Int => grp_pow class8 z) := u_generates.
  Definition all_multiples16 : IsEquiv (fun z : Int => grp_pow class16 z) := v_generates.
  Definition reduced_vanishes (n : nat) (skip8 : 8%nat = n -> Empty)
    (skip16 : 16%nat = n -> Empty) : Contr (reduced_integral_group n based_attachment) :=
    all_off_degrees n skip8 skip16.
  Definition vanishes (k : nat) (skip8 : 8%nat = S k -> Empty)
    (skip16 : 16%nat = S k -> Empty) : Contr (integral_group (S k) based_attachment) :=
    positive_off k skip8 skip16.
End Readback.
Check @attaches_along.
Check @quotient_by_bottom.
Check @whole_integral_classes.
Check @group8.
Check @group0.
Check @group16.
Check @all_multiples8.
Check @all_multiples16.
Check @vanishes.
Check @reduced_vanishes.
Print Assumptions all_multiples8.
Print Assumptions all_multiples16.
Print Assumptions vanishes.
