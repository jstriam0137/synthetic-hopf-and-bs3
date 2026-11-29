(** Coefficient-cover interface, using explicit checked naturality squares. *)
From SyntheticHopf Require Export Cochains.PostCoverSquares.
Unset Allow StrictProp.
Definition post_cover_map := @coefficient_cover_map.
Arguments post_cover_map {H C} pr le weak rank {X Y} f {U} W.
Definition post_cover_natural := @coefficient_cover_natural.
Arguments post_cover_natural {H C} pr le weak rank {X Y} f {U} W s.
