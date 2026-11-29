(** Closed additive statements for the native BS³ octonionic attachment. *)
From HoTT Require Import Basics Types Truncations Pointed Spaces.Int
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From SupplementCohomology Require Import SphericalAttachmentCohomology CayleyPlaneCohomology.
Local Notation P := QuaternionicConsequences.QuaternionicConsequences.cayley_plane.

Definition zero_group : GroupIsomorphism (integral_group 0 P) abgroup_Z := cayley_degree_zero.
Definition eighth_group : GroupIsomorphism (integral_group 8 P) abgroup_Z := cayley_degree_eight.
Definition sixteenth_group : GroupIsomorphism (integral_group 16 P) abgroup_Z := cayley_degree_sixteen.
Definition others (n : nat) (h : 8%nat = S n -> Empty) (k : 16%nat = S n -> Empty) :
  Contr (integral_group (S n) P) := cayley_other_degrees n h k.
Definition eighth_powers : IsEquiv (fun z : Int => grp_pow cayley_eight_generator z) :=
  cayley_eight_generates.
Definition sixteenth_powers : IsEquiv (fun z : Int => grp_pow cayley_sixteen_generator z) :=
  cayley_sixteen_generates.

Check plane_coordinates.
Check zero_group.
Check eighth_group.
Check sixteenth_group.
Check others.
Print Assumptions plane_coordinates.
Print Assumptions zero_group.
Print Assumptions eighth_group.
Print Assumptions sixteenth_group.
Print Assumptions others.
Print Assumptions eighth_powers.
Print Assumptions sixteenth_powers.
