(** Expose the one-parameter filling problem inside the pinned
    Buchholtz--Rijke operation. The square assembly below follows
    Coq-HoTT V9.1, Homotopy/CayleyDickson.v, with its filler as an argument.
    [recovers_cd_op] checks the specialization by reflexivity. *)
From HoTT Require Import Basics Types Classes.interfaces.abstract_algebra
  Cubical.DPath Cubical.PathSquare Pointed.Core Pointed.pSusp
  Homotopy.Suspension Homotopy.Join.Core Homotopy.HSpace.Core Homotopy.CayleyDickson.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Definition NormalizedDiamond (A : Type)
  := forall z : Susp A, Diamond South z North z.

Definition br_diamond (A : Type) : NormalizedDiamond A.
Proof.
  srapply Susp_ind; hnf.
  1: by apply diamond_v_sq.
  1: by apply diamond_h_sq.
  intro a. apply diamond_twist.
Defined.

Section Assembly.
  Context {A : Type} `(CayleyDicksonImaginaroid A) `(!Associative hspace_op).
  Local Instance op' : SgOp (Susp A) := hspace_op.
  Local Instance unit' : MonUnit (Susp A) := hspace_mon_unit.

  Definition phase_parameter (a b c d : Susp A) := conj c * conj a * d * conj b.
  Definition op_from_diamond (D : NormalizedDiamond A)
    : SgOp (pjoin (psusp A) (psusp A)).
  Proof.
    snapply Join_rec2.
    - exact (fun a b => joinl (a * b)).
    - exact (fun a b => joinr (conj a * b)).
    - exact (fun a b => joinr (b * a)).
    - exact (fun a b => joinl ((- b) * conj a)).
    - intros; apply jglue.
    - intros; symmetry; apply jglue.
    - intros; apply jglue.
    - intros; symmetry; apply jglue.
    - intros a b c d; cbn beta.
      symmetry. apply sq_path.
      rewrite <- (lemma1 H a c), <- (lemma2 H Associative0 a b c d),
        <- (lemma3 H b c), <- (lemma4 H Associative0 a b c d).
      refine (sq_GGGG _ _ _ _ _).
      2,4: apply ap.
      1,2,3,4: srapply (Join_rec_beta_jglue _ _
        (fun u v => jglue (a * (c * -u)) (c * (v * b)))).
      refine (sq_cGcG _ _ _).
      1,2: exact (ap_V _ (jglue _ _)).
      refine (@sq_ap _ _ _ _ _ _ _ (jglue _ _) (jglue _ _)^
        (jglue _ _) (jglue _ _)^ _).
      exact (D (phase_parameter a b c d)).
  Defined.

  Definition recovers_cd_op : op_from_diamond (br_diamond A) = cd_op H Associative0
    := idpath.

  Definition compare_to_cd_op `{Funext} (D : NormalizedDiamond A)
    (same_fill : D == br_diamond A) : op_from_diamond D = cd_op H Associative0
    := ap op_from_diamond (path_forall _ _ same_fill) @ recovers_cd_op.
End Assembly.
