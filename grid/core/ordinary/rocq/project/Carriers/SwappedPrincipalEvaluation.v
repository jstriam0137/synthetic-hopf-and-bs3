(** Transport the native diagonal theorem as a theorem about the
    complete marked source. It applies to the actual left-axis principal
    sections as soon as the source-shadow matching path is supplied. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction
  Cochains.RegionCovers Geometry.GridRegions Geometry.ActiveGrid Carriers.PrincipalGrid Carriers.UnitWallCarrier
  Carriers.SwappedPrincipal Carriers.PrincipalEvaluation8 Cochains.SourceComparison8 Carriers.Collage15.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Native.
  Context `{Univalence} (d : nat) (X : Type0).
  Local Notation V := (active_target_region d).
  Local Notation R := (principal_axis_mark d UnitsOnRight).
  Local Notation L := (principal_axis_mark d UnitsOnLeft).
  Local Notation F := (@face 16).
  Local Notation P := (@proper_face 16).
  Local Notation w := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation marked := (CarrierMarkedGrid F).
  Local Notation room := (region_sections17 P F w rk X V).
  Local Notation C8 A := (collage8 (carrier_mark_geometry A) X (carrier_mark_region A) V).
  Local Notation proj A := (collage_target8 (carrier_mark_geometry A) X (carrier_mark_region A) V).
  Local Notation lift A := (shadow_lift8 (carrier_mark_geometry A) X (carrier_mark_region A) V).
  Local Notation forget A := (collage_shadow8 (carrier_mark_geometry A) X (carrier_mark_region A) V).
  Local Notation sec A := (carrier_mark_co8 A X).
  Definition principal_native8 (s : room) : sec R := s.1.1.1.1.1.1.1.1.1.
  Definition principal_native8_identity (s : sec R) :
    res8 P F w rk (fun p (z : region_member V p) => z) s = s.
  Proof. destruct s as [s layer8]. destruct s as [s layer7]. destruct s as [s layer6]. destruct s as [s layer5]. destruct s as [s layer4]. destruct s as [s layer3]. destruct s as [s layer2]. destruct s as [s layer1]. destruct s. reflexivity. Defined.
  Definition principal_right_readback8 (s : sec R) (e : C8 R) (h : lift R s = forget R e) :
    s = principal_native8 (proj R e) :=
    principal_readback8 P F w rk (principal_grid_hprop 16) (principal_grid_decision 16)
      (principal_grid_trans 16) X (region_member V) V (fun p z => z) s e h
    @ principal_native8_identity _.
  Definition marked_principal_readback8 (A : marked) (path : R = A)
    (s : sec A) (e : C8 A) (h : lift A s = forget A e) :
    s = equiv_path _ _ (ap (fun q => sec q) path) (principal_native8 (proj A e)).
  Proof. destruct path. exact (principal_right_readback8 s e h). Defined.
  Definition principal_left_readback8 (s : sec L) (e : C8 L) (h : lift L s = forget L e) :
    s = principal_axis_move8 d X (principal_native8 (proj L e)) :=
    marked_principal_readback8 L (swapped_principal_grid d) s e h.
End Native.
