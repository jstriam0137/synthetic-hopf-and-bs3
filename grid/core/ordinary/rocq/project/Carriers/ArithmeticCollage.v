(** The four rows share the same two coordinate grids; the algebra input
    chooses the already checked output rectangle and its solidity proof. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Export Carriers.CollageBase.
From SyntheticHopf Require Import Carriers.OctonionCarrierCore Geometry.GridBoxes Geometry.GridRegions Carriers.CarrierRestrictionData2
  Geometry.ActiveGrid Algebra.FiniteAlgebra Carriers.ArithmeticCarrier.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Definition arithmetic_collage_geometry `{Funext} (a : HopfAlgebra) : CollageGeometry (grid_cell 16) (grid_cell 16) :=
  {| coll_pr := @proper_face 16; coll_le := @face 16; coll_weak := grid_weaken 16;
     coll_rank := cell_dim 16; coll_tf := @proper_face 16; coll_tl := @face 16;
     coll_tw := grid_weaken 16; coll_dim := cell_dim 16; coll_target := output_region a |}.
Definition arithmetic_collage_identity := face_reflexive 16.
Definition arithmetic_collage_inside `{Funext} a (q p : grid_cell 16) (h : proper_face q p) :
  region_inclusion (output_region a q) (output_region a p) := output_monotone a q p (fst h).
Definition arithmetic_collage_image `{Funext} (a : HopfAlgebra) :=
  output_image a.
