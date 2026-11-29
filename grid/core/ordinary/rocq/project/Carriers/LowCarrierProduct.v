(** Removing all source cells above rank two when the region has that bound.
    The twelve projections all forget contractible sections over absent indices. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Geometry.GridBoxes
  Cochains.RegionCovers Cochains.SectionRestriction Cochains.TerminalField Cochains.SectionHeight
  Geometry.GridRegions Geometry.GridBlocks Geometry.PinnedDimension Geometry.PinnedRectangles
  Geometry.ActiveGrid Algebra.FiniteAlgebra Carriers.ArithmeticCarrier
  Foundations.NormalizedMaps Foundations.NormalizedEvaluation3.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.

Section Height.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (U : C -> Type0) (X : Type0)
    (bound : forall p, U p -> rank p < 3).
  Local Definition impossible k (above : 3 <= k) p (u : U p) (e : rank p = k) : Empty :=
    lt_irrefl k (lt_lt_leq_trans (transport (fun n => n < 3) e (bound p u)) above).

  Local Definition drop4 : cochain4 pr le weak rank U X <~> cochain3 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 3) (certificate le U)
      (fun p e h => impossible 3 (_ : 3 <= 3) p (h p (ident p)) e) _).
  Defined.

  Local Definition drop5 : cochain5 pr le weak rank U X <~> cochain4 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 4) (certificate le U)
      (fun p e h => impossible 4 (_ : 3 <= 4) p (h p (ident p)) e) _).
  Defined.

  Local Definition drop6 : cochain6 pr le weak rank U X <~> cochain5 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 5) (certificate le U)
      (fun p e h => impossible 5 (_ : 3 <= 5) p (h p (ident p)) e) _).
  Defined.

  Local Definition drop7 : cochain7 pr le weak rank U X <~> cochain6 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 6) (certificate le U)
      (fun p e h => impossible 6 (_ : 3 <= 6) p (h p (ident p)) e) _).
  Defined.

  Local Definition drop8 : cochain8 pr le weak rank U X <~> cochain7 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 7) (certificate le U)
      (fun p e h => impossible 7 (_ : 3 <= 7) p (h p (ident p)) e) _).
  Defined.

  Local Definition drop9 : cochain9 pr le weak rank U X <~> cochain8 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 8) (certificate le U)
      (fun p e h => impossible 8 (_ : 3 <= 8) p (h p (ident p)) e) _).
  Defined.

  Local Definition drop10 : cochain10 pr le weak rank U X <~> cochain9 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 9) (certificate le U)
      (fun p e h => impossible 9 (_ : 3 <= 9) p (h p (ident p)) e) _).
  Defined.

  Definition drop15to3 : cochain15 pr le weak rank U X <~> cochain3 pr le weak rank U X :=
    drop4 oE drop5 oE drop6 oE drop7 oE drop8 oE drop9 oE drop10 oE
    drop11 pr le weak rank ident U X (impossible 10 _) oE
    drop12 pr le weak rank ident U X (impossible 11 _) oE
    drop13 pr le weak rank ident U X (impossible 12 _) oE
    drop14 pr le weak rank ident U X (impossible 13 _) oE
    drop15 pr le weak rank ident U X (impossible 14 _).
End Height.

Section Coefficient.
  Context `{Funext} (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Local Notation W := (grid_weaken 16).
  Local Notation F := (@face 16).
  Local Notation P := (@proper_face 16).
  Local Notation rk := (cell_dim 16).
  Local Notation U := (region_member (active_product_region d)).
  Definition arithmetic_reader3 (X : Type0) :=
    canonical_ordinary_reader3 P F W rk (face_reflexive 16) P F W rk (output_region a)
      (fun q p h => output_monotone a q p (fst h)) X (output_solid a X)
      U (active_target_region d) (output_image a).

  Context (low : d+d < 3).
  Definition arithmetic_product_rank p (h : U p) : rk p < 3.
  Proof.
    refine (lt_leq_lt_trans (pinned_product_dimension 8 8 127 _ _ d d _ _ p h) low).
    all: rewrite active_input_dimension by exact (algebra_dimension_bound a); exact _.
  Defined.
  Definition arithmetic_product3_chart (X : Type0) :=
    drop15to3 P F W rk (face_reflexive 16) U X arithmetic_product_rank oE
    active_product_chart d (algebra_dimension_bound a) X.

  Definition arithmetic_low_product (x y : Sphere d) : Sphere d :=
    (arithmetic_product3_chart (Sphere d))^-1
      ((arithmetic_reader3 (Sphere d)).1 (active_target_chart d (algebra_dimension_bound a) (Sphere d) idmap)) (x,y).
End Coefficient.

Definition real_carrier_product `{Funext} := arithmetic_low_product RealAlgebra (_ : 0 + 0 < 3).
Definition complex_carrier_product `{Funext} := arithmetic_low_product ComplexAlgebra (_ : 1 + 1 < 3).

