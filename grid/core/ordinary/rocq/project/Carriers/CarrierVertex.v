(** Read the actual bounded ordinary cochain at a certified vertex.
    Reading the carrier at an input vertex agrees with evaluation at
    every vertex of its solid target box, by the local unit equivalence. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierEvaluation2
  Foundations.NormalizedMaps Carriers.SuppliedCarrierTower Carriers.SetCarrierTower
  Geometry.GridBoxes Geometry.GridRegions Geometry.ActiveGrid Algebra.FiniteAlgebra
  Carriers.ArithmeticCarrier Cochains.FiniteSetAction.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Evaluation.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (U : C -> Type0) (X : Type0) (p : C) (r : rank p = 0%nat) (u : certificate le U p).
  Definition carrier_vertex15 (s : cochain15 pr le weak rank U X) : X :=
    (s.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r u).1.
  Definition carrier_vertex17 (s : cochain17 pr le weak rank U X) : X :=
    (s.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r u).1.
End Evaluation.

Section Vertex.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0)
    (setX : IsHSet X)
    (solid : forall p, IsEquiv (@const17 D tf tl tw dim (region_member (T p)) X)).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation boxunit := (carrier_unit tf tl tw dim T X solid).
  Local Notation selected := (@center _ (models15 pr le weak rank ident tf tl tw dim T inside X solid)).
  Local Definition m0 := selected.1.1.1.1.1.1.1.1.1.1.1.1.1.1.
  Local Definition vertex_reader p (r : rank p = 0%nat) :
    NormalizedMap (one (T p)) idmap :=
    (fun a => ((m0 p r).1 a).1; fun x => ((m0 p r).2 x).1).

  Definition set_reader_vertex U V (image : CarrierImage tl T U V)
    p (r : rank p = 0%nat) (u : certificate le U p)
    t (d : dim t = 0%nat) (w : certificate tl (region_member (T p)) t)
    (s : region_sections17 tf tl tw dim X V) :
    carrier_vertex15 pr le weak rank U X p r u
      ((canonical_set_reader15 pr le weak rank ident tf tl tw dim T inside X setX solid U V image).1 s)
    = carrier_vertex17 tf tl tw dim (region_member V) X t d
      (map_certificate tl (cell_image le ident tl T image u) w) s.
  Proof.
    pose (eval := carrier_vertex17 tf tl tw dim (region_member (T p)) X t d w).
    pose (compare := compare_normalized (boxunit p) idmap (vertex_reader p r)
      (eval; fun _ => idpath)).
    exact (ap (fun h => h.1 (restrict_region_sections17 tf tl tw dim X
      (cell_image le ident tl T image u) s)) compare).
  Defined.
End Vertex.

Section Finite.
  Context `{Funext} (a : HopfAlgebra) (X : Type0) (setX : IsHSet X).
  Local Notation d := (algebra_dimension a).
  Local Notation F := (@face 16).
  Local Notation P := (@proper_face 16).
  Local Notation w := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation U := (region_member (active_product_region d)).
  Local Notation V := (active_target_region d).
  Definition finite_set_reader_vertex p (rp : rk p = 0%nat) (u : certificate F U p)
    t (rt : rk t = 0%nat) (v : certificate F (region_member (output_region a p)) t)
    (s : region_sections17 P F w rk X V) :
    carrier_vertex15 P F w rk U X p rp u ((finite_set_reader a X setX).1 s) =
    carrier_vertex17 P F w rk (region_member V) X t rt
      (map_certificate F (cell_image F (face_reflexive 16) F (output_region a) (output_image a) u) v) s :=
    set_reader_vertex P F w rk (face_reflexive 16) P F w rk (output_region a)
      (fun q p h => output_monotone a q p (fst h)) X setX (output_solid a X)
      U V (output_image a) p rp u t rt v s.
End Finite.

