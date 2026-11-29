(** Small-universe instances for the fixed grid and coefficients. Each is
    notation for the original declaration with its universes specified. *)
From SyntheticHopf Require Import Carriers.CarrierAxisChoice Carriers.JointEvaluation8 Carriers.JointComparisons3
  Cochains.SourceComparison8 Carriers.Collage15 Carriers.CarrierRestrictionData2 Carriers.CollageBase Cochains.GradedSections Cochains.CochainMatching.
Unset Allow StrictProp.
Notation tiny_carrier_fill8 := (carrier_fill8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_carrier_value8 := (carrier_value8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_carrier_hit8 := (carrier_hit8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_carrier_link8 := (carrier_link8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_joint_carried8 := (joint_carried8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_joint0 := (joint0@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_joint_const0 := (joint_const0@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_collage8 := (collage8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_collage0 := (collage0@{Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_shadow8 := (shadow8@{Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_shadow_lift8 := (shadow_lift8@{Set}) (only parsing).
Notation tiny_collage_shadow8 := (collage_shadow8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_collage_target8 := (collage_target8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_collage_const0 := (collage_const0@{Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_cochain8 := (cochain8@{Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation tiny_proper_region := (proper_region@{Set Set Set Set}) (only parsing).
Notation tiny_transport_two := (transport_two@{Set Set Set}) (only parsing).
