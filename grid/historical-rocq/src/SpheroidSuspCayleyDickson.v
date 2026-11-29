From HoTT Require Import Basics Types.
Require Import HoTT.Classes.interfaces.abstract_algebra.
Require Import HoTT.Cubical.DPath HoTT.Cubical.PathSquare
  HoTT.Cubical.PathCube.
Require Import HoTT.Homotopy.CayleyDickson.
Require Import HoTT.Homotopy.HSpace.Core.
Require Import HoTT.Homotopy.Join.Core.
Require Import HoTT.Homotopy.Suspension.
Require Import HoTT.Pointed.
Require Import HoTT.Pointed.pSusp.
Require Import OctonionicHopf.JoinRec2Cube.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope mc_mult_scope.

Definition diamond_twist_from_south {A : Type} (m : Susp A)
  (k : South = m) (a : A)
  : DPath (fun x => Diamond m x North x) (merid a)
      (diamond_v_sq m North 1)
      (diamond_h_sq North South k^).
Proof.
  destruct k.
  apply diamond_twist.
Defined.

(**
  The Cayley--Dickson join multiplication only needs a spheroid on a
  suspension.  The library states the theorem through the stronger notion of
  an imaginaroid on the desuspension.  This version exposes the weaker and
  more useful hypothesis; the proof is the same HIT construction, including
  its suspension diamond coherence.
*)
Section SpheroidSuspensionHSpace.

  Context {A : Type} `(CayleyDicksonSpheroid (psusp A)).
  Local Existing Instance H.
  Context `(!Associative (@hspace_op (psusp A) _)).

  Local Instance spheroid_susp_negate : Negate (Susp A)
    := @cds_negate (psusp A) H.
  Local Instance spheroid_susp_conjugate : Conjugate (Susp A)
    := @cds_conjug (psusp A) H.
  Local Instance spheroid_susp_op : SgOp (Susp A)
    := @hspace_op (psusp A) (@cds_hspace (psusp A) H).
  Local Instance spheroid_susp_unit : MonUnit (Susp A) := hspace_mon_unit.
  Local Instance spheroid_susp_left_identity
    : LeftIdentity spheroid_susp_op mon_unit
    := @hspace_left_identity (psusp A) (@cds_hspace (psusp A) H).
  Local Instance spheroid_susp_right_identity
    : RightIdentity spheroid_susp_op mon_unit
    := @hspace_right_identity (psusp A) (@cds_hspace (psusp A) H).
  Local Instance spheroid_susp_negate_inv
    : Involutive spheroid_susp_negate
    := @cds_negate_inv (psusp A) H.
  Local Instance spheroid_susp_conjugate_inv
    : Involutive spheroid_susp_conjugate
    := @cds_conjug_inv (psusp A) H.
  Local Instance spheroid_susp_conjugate_unit
    : IsUnitPreserving spheroid_susp_conjugate
    := @cds_conjug_unit_pres (psusp A) H.
  Local Instance spheroid_susp_conjugate_left_inverse
    : LeftInverse spheroid_susp_op spheroid_susp_conjugate mon_unit
    := @cds_conjug_left_inv (psusp A) H.
  Local Instance spheroid_susp_conjugate_distr
    : DistrOpp spheroid_susp_op spheroid_susp_conjugate
    := @cds_conjug_distr (psusp A) H.
  Local Instance spheroid_susp_swap
    : SwapOp spheroid_susp_negate spheroid_susp_conjugate
    := @cds_swapop (psusp A) H.
  Local Instance spheroid_susp_factorneg_right
    : FactorNegRight spheroid_susp_negate spheroid_susp_op
    := @cds_factorneg_r (psusp A) H.
  Local Instance spheroid_susp_factorneg_left
    : FactorNegLeft spheroid_susp_negate spheroid_susp_op
    := @cds_factorneg_l (psusp A) H.
  Local Instance spheroid_susp_conjugate_right_inverse
    : RightInverse spheroid_susp_op spheroid_susp_conjugate mon_unit
    := @cds_conjug_right_inv (psusp A) H.

  Context (spheroid_neg_unit_south : - mon_unit = @South A).

  Section Lemmata.

    Context (a b c d : Susp A).

    Local Definition f := (fun x => a * (c * -x)).
    Local Definition g := (fun y => c * (y * b)).

    Lemma spheroid_susp_lemma1 : f (- mon_unit) = a * c.
    Proof.
      unfold f; apply ap.
      exact (ap (fun z => c * z)
        (@involutive _ spheroid_susp_negate
          spheroid_susp_negate_inv mon_unit)
        @ hspace_right_identity c).
    Defined.

    Lemma spheroid_susp_lemma2
      : f (conj c * conj a * d * conj b) = (-d) * conj b.
    Proof.
      unfold f.
      rewrite 2 factorneg_r.
      rewrite 3 simple_associativity.
      rewrite <- distropp.
      rewrite (right_inverse (a * c)).
      rewrite (left_identity d).
      symmetry.
      apply factorneg_l.
    Defined.

    Lemma spheroid_susp_lemma3 : g mon_unit = c * b.
    Proof.
      unfold g; apply ap.
      apply left_identity.
    Defined.

    Lemma spheroid_susp_lemma4
      : g (conj c * conj a * d * conj b) = conj a * d.
    Proof.
      unfold g.
      rewrite 2 simple_associativity.
      rewrite <- simple_associativity.
      rewrite left_inverse.
      rewrite right_identity.
      rewrite 2 simple_associativity.
      rewrite right_inverse.
      rewrite <- simple_associativity.
      apply left_identity.
    Defined.

  End Lemmata.

  Arguments f {_ _}.
  Arguments g {_ _}.

  Local Definition spheroid_cd_AC (a c : Susp A)
    : Join (Susp A) (Susp A) := joinl (a * c).
  Local Definition spheroid_cd_AD (a d : Susp A)
    : Join (Susp A) (Susp A) := joinr (conj a * d).
  Local Definition spheroid_cd_BC (b c : Susp A)
    : Join (Susp A) (Susp A) := joinr (c * b).
  Local Definition spheroid_cd_BD (b d : Susp A)
    : Join (Susp A) (Susp A) := joinl ((- d) * conj b).

  Local Definition spheroid_cd_gAx (a c d : Susp A)
    : spheroid_cd_AC a c = spheroid_cd_AD a d
    := jglue (a * c) (conj a * d).
  Local Definition spheroid_cd_gBx (b c d : Susp A)
    : spheroid_cd_BC b c = spheroid_cd_BD b d
    := (jglue ((- d) * conj b) (c * b))^.
  Local Definition spheroid_cd_gxC (c a b : Susp A)
    : spheroid_cd_AC a c = spheroid_cd_BC b c
    := jglue (a * c) (c * b).
  Local Definition spheroid_cd_gxD (d a b : Susp A)
    : spheroid_cd_AD a d = spheroid_cd_BD b d
    := (jglue ((- d) * conj b) (conj a * d))^.

  (** The single suspension square from which the Cayley--Dickson boundary
      is obtained.  Naming this core retains its higher naturality. *)
  Definition spheroid_susp_cd_parameter
    (a b c d : Susp A) : Susp A
    := conj c * conj a * d * conj b.

  Definition spheroid_susp_cd_diamond (s : Susp A)
    : Diamond (- mon_unit) s mon_unit s.
  Proof.
    revert s.
    srapply Susp_ind; hnf.
    1: by apply diamond_v_sq.
    1: exact (diamond_h_sq North South spheroid_neg_unit_south).
    intro x.
    refine (dp_concat_r
      (diamond_twist_from_south (-mon_unit)
        spheroid_neg_unit_south^ x) _).
    exact (ap (diamond_h_sq North South)
      (inv_V spheroid_neg_unit_south)).
  Defined.

  Definition spheroid_susp_cd_map
    (a b c : Susp A)
    : Join (Susp A) (Susp A) -> Join (Susp A) (Susp A)
    := Join_rec
      (fun x => joinl (@f a c x))
      (fun y => joinr (@g b c y))
      (fun x y => jglue (@f a c x) (@g b c y)).

  Definition spheroid_susp_cd_core_square
    (a b c d : Susp A)
    := sq_ap (spheroid_susp_cd_map a b c)
      (spheroid_susp_cd_diamond
        (spheroid_susp_cd_parameter a b c d)).

  Definition spheroid_susp_cd_map_glue_beta
    (a b c x y : Susp A)
    : ap (spheroid_susp_cd_map a b c) (jglue x y)
      = jglue (@f a c x) (@g b c y)
    := Join_rec_beta_jglue _ _ _ x y.

  Definition spheroid_susp_cd_map_inverse_glue_beta
    (a b c x y : Susp A)
    : ap (spheroid_susp_cd_map a b c) (inverse (jglue x y))
      = inverse (jglue (@f a c x) (@g b c y))
    := ap_V _ (jglue x y) @
       inverse2 (spheroid_susp_cd_map_glue_beta a b c x y).

  Lemma spheroid_susp_cd_core_to_left
    (a b c d : Susp A)
    : PathSquare
        (ap (spheroid_susp_cd_map a b c)
          (jglue (- mon_unit) mon_unit))
        (spheroid_cd_gxC c a b)
        (ap joinl (spheroid_susp_lemma1 a c))
        (ap joinr (spheroid_susp_lemma3 b c)).
  Proof.
    unfold spheroid_cd_gxC.
    exact (sq_Gccc
      (spheroid_susp_cd_map_glue_beta a b c
        (- mon_unit) mon_unit)^
      (sq_tr (join_natsq_v
        (spheroid_susp_lemma1 a c)
        (spheroid_susp_lemma3 b c)))).
  Defined.

  Lemma spheroid_susp_cd_core_to_right
    (a b c d : Susp A)
    : PathSquare
        (ap (spheroid_susp_cd_map a b c)
          (jglue
            (spheroid_susp_cd_parameter a b c d)
            (spheroid_susp_cd_parameter a b c d))^)
        (spheroid_cd_gxD d a b)
        (ap joinr (spheroid_susp_lemma4 a b c d))
        (ap joinl (spheroid_susp_lemma2 a b c d)).
  Proof.
    unfold spheroid_cd_gxD.
    exact (sq_Gccc
      (spheroid_susp_cd_map_inverse_glue_beta a b c
        (spheroid_susp_cd_parameter a b c d)
        (spheroid_susp_cd_parameter a b c d))^
      (sq_tr (sq_flip_h (join_natsq_v
        (spheroid_susp_lemma2 a b c d)
        (spheroid_susp_lemma4 a b c d))))).
  Defined.

  Lemma spheroid_susp_cd_core_to_top
    (a b c d : Susp A)
    : PathSquare
        (ap (spheroid_susp_cd_map a b c)
          (jglue (- mon_unit)
            (spheroid_susp_cd_parameter a b c d)))
        (spheroid_cd_gAx a c d)
        (ap joinl (spheroid_susp_lemma1 a c))
        (ap joinr (spheroid_susp_lemma4 a b c d)).
  Proof.
    unfold spheroid_cd_gAx.
    exact (sq_Gccc
      (spheroid_susp_cd_map_glue_beta a b c (- mon_unit)
        (spheroid_susp_cd_parameter a b c d))^
      (sq_tr (join_natsq_v
        (spheroid_susp_lemma1 a c)
        (spheroid_susp_lemma4 a b c d)))).
  Defined.

  Lemma spheroid_susp_cd_core_to_bottom
    (a b c d : Susp A)
    : PathSquare
        (ap (spheroid_susp_cd_map a b c)
          (jglue
            (spheroid_susp_cd_parameter a b c d) mon_unit)^)
        (spheroid_cd_gBx b c d)
        (ap joinr (spheroid_susp_lemma3 b c))
        (ap joinl (spheroid_susp_lemma2 a b c d)).
  Proof.
    unfold spheroid_cd_gBx.
    exact (sq_Gccc
      (spheroid_susp_cd_map_inverse_glue_beta a b c
        (spheroid_susp_cd_parameter a b c d) mon_unit)^
      (sq_tr (sq_flip_h (join_natsq_v
        (spheroid_susp_lemma2 a b c d)
        (spheroid_susp_lemma3 b c))))).
  Defined.

  Definition spheroid_susp_cd_boundary_square_and_cube
    (a b c d : Susp A)
    : { boundary : PathSquare
          (spheroid_cd_gxC c a b) (spheroid_cd_gxD d a b)
          (spheroid_cd_gAx a c d) (spheroid_cd_gBx b c d) &
        PathCube
          (spheroid_susp_cd_core_square a b c d) boundary
          (spheroid_susp_cd_core_to_left a b c d)
          (spheroid_susp_cd_core_to_right a b c d)
          (spheroid_susp_cd_core_to_top a b c d)
          (spheroid_susp_cd_core_to_bottom a b c d) }.
  Proof.
    apply cu_fill_right.
  Defined.

  Definition spheroid_susp_cd_boundary_square
    (a b c d : Susp A)
    := (spheroid_susp_cd_boundary_square_and_cube a b c d).1.

  Definition spheroid_susp_cd_boundary_normalize_cube
    (a b c d : Susp A)
    : PathCube
        (spheroid_susp_cd_core_square a b c d)
        (spheroid_susp_cd_boundary_square a b c d)
        (spheroid_susp_cd_core_to_left a b c d)
        (spheroid_susp_cd_core_to_right a b c d)
        (spheroid_susp_cd_core_to_top a b c d)
        (spheroid_susp_cd_core_to_bottom a b c d)
    := (spheroid_susp_cd_boundary_square_and_cube a b c d).2.

  (** The two-dimensional boundary used by the double join recursor.  It is
      named separately so that the coherent beta cube of [Join_rec2_sq]
      remains available to later stages. *)
  Definition spheroid_susp_cd_boundary_old (a b c d : Susp A)
    : spheroid_cd_gAx a c d @ spheroid_cd_gxD d a b
      = spheroid_cd_gxC c a b @ spheroid_cd_gBx b c d.
  Proof.
    unfold spheroid_cd_gAx, spheroid_cd_gxD,
      spheroid_cd_gxC, spheroid_cd_gBx.
    unfold spheroid_cd_AC, spheroid_cd_AD,
      spheroid_cd_BC, spheroid_cd_BD.
    cbn beta.
    symmetry.
    apply sq_path.
    rewrite <- (spheroid_susp_lemma1 a c).
    rewrite <- (spheroid_susp_lemma2 a b c d).
    rewrite <- (spheroid_susp_lemma3 b c).
    rewrite <- (spheroid_susp_lemma4 a b c d).
    refine (sq_GGGG _ _ _ _ _).
    2,4: apply ap.
    1,2,3,4: srapply (Join_rec_beta_jglue _ _
      (fun a b => jglue (f a) (g b))).
    refine (sq_cGcG _ _ _).
    1,2: exact (ap_V _ (jglue _ _ )).
    exact (spheroid_susp_cd_core_square a b c d).
  Defined.

  Definition spheroid_susp_cd_boundary (a b c d : Susp A)
    : spheroid_cd_gAx a c d @ spheroid_cd_gxD d a b
      = spheroid_cd_gxC c a b @ spheroid_cd_gBx b c d
    := sq_path^-1
      (sq_tr^-1 (spheroid_susp_cd_boundary_square a b c d)).

  Definition spheroid_susp_cd_boundary_beta
    (a b c d : Susp A)
    : sq_tr (sq_path (spheroid_susp_cd_boundary a b c d))
      = spheroid_susp_cd_boundary_square a b c d.
  Proof.
    unfold spheroid_susp_cd_boundary.
    rewrite eisretr.
    apply eisretr.
  Defined.

  #[export] Instance spheroid_susp_cd_op
    : SgOp (pjoin (psusp A) (psusp A))
    := @Join_rec2_sq (Susp A) (Susp A) (Susp A) (Susp A)
         (Join (Susp A) (Susp A))
         spheroid_cd_AC spheroid_cd_AD spheroid_cd_BC spheroid_cd_BD
         spheroid_cd_gAx spheroid_cd_gBx spheroid_cd_gxC spheroid_cd_gxD
         spheroid_susp_cd_boundary.

  Definition spheroid_susp_cd_beta_first_left
    (a b c : Susp A)
    : ap (fun x => spheroid_susp_cd_op x (joinl c)) (jglue a b)
      = spheroid_cd_gxC c a b.
  Proof.
    exact (@Join_rec2_sq_beta_first_left
      (Susp A) (Susp A) (Susp A) (Susp A)
      (Join (Susp A) (Susp A))
      spheroid_cd_AC spheroid_cd_AD spheroid_cd_BC spheroid_cd_BD
      spheroid_cd_gAx spheroid_cd_gBx spheroid_cd_gxC spheroid_cd_gxD
      spheroid_susp_cd_boundary a b c).
  Defined.

  Definition spheroid_susp_cd_beta_first_right
    (a b d : Susp A)
    : ap (fun x => spheroid_susp_cd_op x (joinr d)) (jglue a b)
      = spheroid_cd_gxD d a b.
  Proof.
    exact (@Join_rec2_sq_beta_first_right
      (Susp A) (Susp A) (Susp A) (Susp A)
      (Join (Susp A) (Susp A))
      spheroid_cd_AC spheroid_cd_AD spheroid_cd_BC spheroid_cd_BD
      spheroid_cd_gAx spheroid_cd_gBx spheroid_cd_gxC spheroid_cd_gxD
      spheroid_susp_cd_boundary a b d).
  Defined.

  Definition spheroid_susp_cd_beta_second_left
    (a c d : Susp A)
    : ap (spheroid_susp_cd_op (joinl a)) (jglue c d)
      = spheroid_cd_gAx a c d.
  Proof.
    exact (@Join_rec2_sq_beta_second_left
      (Susp A) (Susp A) (Susp A) (Susp A)
      (Join (Susp A) (Susp A))
      spheroid_cd_AC spheroid_cd_AD spheroid_cd_BC spheroid_cd_BD
      spheroid_cd_gAx spheroid_cd_gBx spheroid_cd_gxC spheroid_cd_gxD
      spheroid_susp_cd_boundary a c d).
  Defined.

  Definition spheroid_susp_cd_beta_second_right
    (b c d : Susp A)
    : ap (spheroid_susp_cd_op (joinr b)) (jglue c d)
      = spheroid_cd_gBx b c d.
  Proof.
    exact (@Join_rec2_sq_beta_second_right
      (Susp A) (Susp A) (Susp A) (Susp A)
      (Join (Susp A) (Susp A))
      spheroid_cd_AC spheroid_cd_AD spheroid_cd_BC spheroid_cd_BD
      spheroid_cd_gAx spheroid_cd_gBx spheroid_cd_gxC spheroid_cd_gxD
      spheroid_susp_cd_boundary b c d).
  Defined.

  Definition spheroid_susp_cd_beta_cube
    (a b c d : Susp A)
    : PathCube
        (sq_G1 (spheroid_susp_cd_beta_first_left a b c))
        (sq_G1 (spheroid_susp_cd_beta_first_right a b d))
        (sq_ap011 spheroid_susp_cd_op (jglue a b) (jglue c d))
        (sq_tr (sq_path (spheroid_susp_cd_boundary a b c d)))
        (sq_1G (spheroid_susp_cd_beta_second_left a c d))
        (sq_1G (spheroid_susp_cd_beta_second_right b c d)).
  Proof.
    exact (@Join_rec2_sq_beta_cube
      (Susp A) (Susp A) (Susp A) (Susp A)
      (Join (Susp A) (Susp A))
      spheroid_cd_AC spheroid_cd_AD spheroid_cd_BC spheroid_cd_BD
      spheroid_cd_gAx spheroid_cd_gBx spheroid_cd_gxC spheroid_cd_gxD
      spheroid_susp_cd_boundary a b c d).
  Defined.

  Definition spheroid_susp_cd_beta_cube_normalized
    (a b c d : Susp A)
    : PathCube
        (sq_G1 (spheroid_susp_cd_beta_first_left a b c))
        (sq_G1 (spheroid_susp_cd_beta_first_right a b d))
        (sq_ap011 spheroid_susp_cd_op (jglue a b) (jglue c d))
        (spheroid_susp_cd_boundary_square a b c d)
        (sq_1G (spheroid_susp_cd_beta_second_left a c d))
        (sq_1G (spheroid_susp_cd_beta_second_right b c d)).
  Proof.
    exact (cu_cccGcc (spheroid_susp_cd_boundary_beta a b c d)
      (spheroid_susp_cd_beta_cube a b c d)).
  Defined.

  #[export] Instance spheroid_susp_cd_op_left_identity
    : LeftIdentity spheroid_susp_cd_op pt.
  Proof.
    refine (@Join_ind_Flr (Susp A) (Susp A)
      (spheroid_susp_cd_op pt)
      (fun a => ap (fun z => @joinl (Susp A) (Susp A) z)
        (hspace_left_identity a))
      (fun b => ap (fun z => @joinr (Susp A) (Susp A) z)
        (ap (fun z => z * b) preserves_mon_unit
          @ hspace_left_identity b)) _).
    intros a b.
    lhs napply whiskerR.
    1: exact (Join_rec_beta_jglue _ _ _ a b).
    symmetry.
    apply join_natsq.
  Defined.

  #[export] Instance spheroid_susp_cd_op_right_identity
    : RightIdentity spheroid_susp_cd_op pt.
  Proof.
    snapply Join_ind_Flr.
    1: exact (fun _ => ap joinl (hspace_right_identity _)).
    1: exact (fun _ => ap joinr (hspace_left_identity _)).
    intros a b.
    lhs napply whiskerR.
    1: exact (Join_rec_beta_jglue _ _ _ a b).
    simpl; symmetry.
    apply join_natsq.
  Defined.

  #[export] Instance hspace_spheroid_susp_assoc
    : IsHSpace (pjoin (psusp A) (psusp A))
    := {}.

End SpheroidSuspensionHSpace.
