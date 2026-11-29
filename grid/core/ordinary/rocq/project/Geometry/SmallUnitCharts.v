(** The small unit chart uses the coefficient universe of its room. *)
From SyntheticHopf Require Import Geometry.ActiveUnitEvaluation Geometry.ActiveUnitBoxes.
Unset Allow StrictProp.
Notation small_active_left_slice_chart := (active_left_slice_chart@{_}) (only parsing).
Notation small_active_left_inner_south := (active_left_inner_south@{_}) (only parsing).
Notation small_active_left_box_rectangles := (active_left_box_rectangles@{Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
