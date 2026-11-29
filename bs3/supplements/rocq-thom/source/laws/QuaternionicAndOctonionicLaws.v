(** A closed client for the two quaternionic multiplications on the BS³ branch
    and the octonionic product used by its plane-derived Hopf family. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Homotopy.HSpace.Core
  Homotopy.Hopf Modalities.ReflectiveSubuniverse Classes.interfaces.canonical_names.
From HoTT.Axioms Require Import Univalence.
From QuaternionicAssociativity Require Import FiniteQuaternionCoefficient.
From SupplementReuse Require Import SuspensionLaws AttachmentConnectivity.
Require QuaternionicConsequences CDSelectedOctonionicHopf.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Local Opaque SyntheticS3Delooping.SyntheticS3Delooping.BS3
  SyntheticS3Delooping.SyntheticS3Delooping.loop_BS3
  SyntheticS3Delooping.SyntheticS3Delooping.BS3_connected
  quaternionic_associator_defect.
Local Notation Q := QuaternionicConsequences.QuaternionicConsequences.multiply.
Local Notation e := (SphereUniverses.SphereUniverses.in_base_universe
  SyntheticS3Delooping.SyntheticS3Delooping.loop_BS3)^-1*.
Local Notation H := (DeloopedCoherence.DeloopedCoherence.hspace e).

Definition loop_product_readback (x y : psphere 3) : @hspace_op _ H x y = Q x y := 1.
Definition loop_product_defect_null : quaternionic_associator_defect H = idpath :=
  quaternionic_defect_null_of_associator H
    QuaternionicConsequences.QuaternionicConsequences.associator.
Definition selected_product_defect_null :
  quaternionic_associator_defect HopfStage.sphere3_hspace = idpath :=
  quaternionic_defect_null_of_associator HopfStage.sphere3_hspace
    CDSelectedOctonionicHopf.CDSelectedOctonionicHopf.associator.

Definition plane_octonions : IsHSpace (psphere 7) :=
  OctonionicHopf.OctonionicHopf.unit_octonions e H
    (DeloopedCoherence.DeloopedCoherence.preserves e)
    QuaternionicConsequences.QuaternionicConsequences.plane_associator.

Local Opaque hopf_construction OctonionicHopf.OctonionicHopf.unit_octonions.
Definition family_readback :
  {division : forall a, IsEquiv (@hspace_op _ plane_octonions a) &
    @hopf_construction univalence_axiom (psphere 7) plane_octonions division
    = QuaternionicConsequences.QuaternionicConsequences.octonionic_family}.
Proof.
  eexists. reflexivity.
Defined.

Definition octonion_flexible := flexible (psphere 6) plane_octonions.
Definition octonion_alternative_left := alternative_left (psphere 6) plane_octonions.
Definition octonion_alternative_right := alternative_right (psphere 6) plane_octonions.
Definition octonion_moufang_left_unit := moufang_left_unit (psphere 6) plane_octonions.
Definition octonion_moufang_middle_unit := moufang_middle_unit (psphere 6) plane_octonions.
Definition octonion_moufang_right_unit := moufang_right_unit (psphere 6) plane_octonions.

Definition cayley_line_connected :
  IsConnMap 14 QuaternionicConsequences.QuaternionicConsequences.cayley_line :=
  connected_cofiber_inclusion 14 QuaternionicConsequences.QuaternionicConsequences.octonionic_projection
    (isconnected_sn 13).

Definition restrict_to_cayley_line (Z : Type) (t : IsTrunc 14 Z) :
  (QuaternionicConsequences.QuaternionicConsequences.cayley_plane -> Z) <~> (psphere 8 -> Z) :=
  @equiv_o_conn_map 14 _ _ _ QuaternionicConsequences.QuaternionicConsequences.cayley_line
    cayley_line_connected (fun _ => Z) (fun _ => t).
