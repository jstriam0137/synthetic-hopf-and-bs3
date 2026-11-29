From HoTT Require Import Basics Types.
Require Import HoTT.Classes.interfaces.canonical_names.
Require Import HoTT.Cubical.PathSquare HoTT.Cubical.PathCube.
Require Import HoTT.Homotopy.CayleyDickson.
Require Import HoTT.Homotopy.HSpace.Core.
Require Import HoTT.Homotopy.HSpaceS1.
Require Import HoTT.Homotopy.Join.Core.
Require Import HoTT.Homotopy.Suspension.
Require Import HoTT.Pointed.
Require Import HoTT.Spaces.Spheres.
Require Import OctonionicHopf.ComplexStage.
Require Import OctonionicHopf.QuaternionStage.
Require Import OctonionicHopf.SpheroidSuspCayleyDickson.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** The quaternion multiplication rebuilt with the coherent double-join
    recursor.  Its four constructor formulas are the usual Cayley--Dickson
    formulas, while [coherent_quaternion_beta_cube] retains their mixed
    glue computation as a six-faced cube. *)
Section QuaternionCoherentStage.

  Context `{Univalence}.

  Local Instance coherent_complex_associative : Associative sgop_s1
    := associative_sgop_s1.

  Local Instance complex_cds
    : CayleyDicksonSpheroid (psusp (Sphere 0))
    := @cds_susp_cdi (Sphere 0) imaginaroid_sphere0.

  Definition complex_neg_unit_south
    : @cds_negate (psusp (Sphere 0)) complex_cds
        (@hspace_mon_unit (psusp (Sphere 0))
          (@cds_hspace (psusp (Sphere 0)) complex_cds))
      = @South (Sphere 0)
    := 1.

  Definition coherent_quaternion_op : SgOp quaternion_carrier
    := @spheroid_susp_cd_op (Sphere 0) complex_cds
         coherent_complex_associative complex_neg_unit_south.

  Definition coherent_quaternion_mul
    : quaternion_carrier -> quaternion_carrier -> quaternion_carrier
    := @sg_op quaternion_carrier coherent_quaternion_op.

  Definition coherent_quaternion_hspace : IsHSpace quaternion_carrier
    := @hspace_spheroid_susp_assoc (Sphere 0) complex_cds
         coherent_complex_associative complex_neg_unit_south.

  Definition coherent_quaternion_beta_cube
    (a b c d : Sphere 1)
    := @spheroid_susp_cd_beta_cube (Sphere 0) complex_cds
         coherent_complex_associative complex_neg_unit_south a b c d.

  Definition coherent_quaternion_beta_cube_normalized
    (a b c d : Sphere 1)
    := @spheroid_susp_cd_beta_cube_normalized (Sphere 0) complex_cds
         coherent_complex_associative complex_neg_unit_south a b c d.

  Definition coherent_quaternion_boundary_normalize_cube
    (a b c d : Sphere 1)
    := @spheroid_susp_cd_boundary_normalize_cube (Sphere 0) complex_cds
         coherent_complex_associative complex_neg_unit_south a b c d.

  Definition coherent_quaternion_boundary_square
    (a b c d : Sphere 1)
    := @spheroid_susp_cd_boundary_square (Sphere 0) complex_cds
         coherent_complex_associative complex_neg_unit_south a b c d.

  Definition coherent_qmul_glue_L (a b c : Sphere 1)
    : ap (fun x => coherent_quaternion_mul x (joinl c)) (jglue a b)
      = jglue (sgop_s1 a c) (sgop_s1 c b).
  Proof.
    exact (@spheroid_susp_cd_beta_first_left
      (Sphere 0) complex_cds coherent_complex_associative
      complex_neg_unit_south a b c).
  Defined.

  Definition coherent_qmul_glue_R (a b d : Sphere 1)
    : ap (fun x => coherent_quaternion_mul x (joinr d)) (jglue a b)
      = (jglue
          (sgop_s1 (complex_neg d) (complex_conj b))
          (sgop_s1 (complex_conj a) d))^.
  Proof.
    exact (@spheroid_susp_cd_beta_first_right
      (Sphere 0) complex_cds coherent_complex_associative
      complex_neg_unit_south a b d).
  Defined.

  Definition coherent_qmul_L_glue (a c d : Sphere 1)
    : ap (coherent_quaternion_mul (joinl a)) (jglue c d)
      = jglue (sgop_s1 a c) (sgop_s1 (complex_conj a) d).
  Proof.
    exact (@spheroid_susp_cd_beta_second_left
      (Sphere 0) complex_cds coherent_complex_associative
      complex_neg_unit_south a c d).
  Defined.

  Definition coherent_qmul_R_glue (b c d : Sphere 1)
    : ap (coherent_quaternion_mul (joinr b)) (jglue c d)
      = (jglue
          (sgop_s1 (complex_neg d) (complex_conj b))
          (sgop_s1 c b))^.
  Proof.
    exact (@spheroid_susp_cd_beta_second_right
      (Sphere 0) complex_cds coherent_complex_associative
      complex_neg_unit_south b c d).
  Defined.

End QuaternionCoherentStage.
