From HoTT Require Import Basics Types.
Require Import HoTT.Cubical.PathSquare HoTT.Cubical.PathCube
  HoTT.Cubical.DPathSquare.
Require Import HoTT.Homotopy.Join.Core.

Local Open Scope path_scope.

(** The vertical form of dependent naturality.  This is the orientation
    needed when a homotopy between path-valued sections is viewed as a
    cube: its endpoint components become the left and right faces. *)
Definition dp_apD_nat_v
  {A : Type} {P : A -> Type} {f g : forall x, P x} {x y : A}
  (q : f == g) (p : x = y)
  : DPathSquare P (sq_refl_v p)
      (q x) (q y) (apD f p) (apD g p).
Proof.
  destruct p.
  apply sq_refl_h.
Defined.

(** Unit laws in the two precise orientations produced by cube
    concatenation below. *)
Definition sq_concat_h_G1_refl
  {X : Type} {x y : X} {p p' : x = y} (e : p = p')
  : sq_concat_h (sq_G1 e) (sq_refl_h p') = sq_G1 e.
Proof.
  destruct e, p.
  reflexivity.
Defined.

Definition sq_concat_v_refl_1G
  {X : Type} {x y : X} {p p' : x = y} (e : p = p')
  : sq_concat_v (sq_refl_v p) (sq_1G e) = sq_1G e.
Proof.
  destruct e, p.
  reflexivity.
Defined.

(** A square-oriented join eliminator for homotopies. *)
Definition Join_ind_FlFr_sq
  {A B P : Type} (f g : Join A B -> P)
  (Hl : forall a, f (joinl a) = g (joinl a))
  (Hr : forall b, f (joinr b) = g (joinr b))
  (Hglue : forall a b,
    PathSquare (Hl a) (Hr b)
      (ap f (jglue a b)) (ap g (jglue a b)))
  : f == g
  := Join_ind (fun x => f x = g x) Hl Hr
       (fun a b => sq_dp^-1 (Hglue a b)).

Definition Join_ind_FlFr_sq_beta
  {A B P : Type} (f g : Join A B -> P)
  (Hl : forall a, f (joinl a) = g (joinl a))
  (Hr : forall b, f (joinr b) = g (joinr b))
  (Hglue : forall a b,
    PathSquare (Hl a) (Hr b)
      (ap f (jglue a b)) (ap g (jglue a b)))
  (a : A) (b : B)
  : sq_dp (apD (Join_ind_FlFr_sq f g Hl Hr Hglue) (jglue a b))
    = Hglue a b.
Proof.
  unfold Join_ind_FlFr_sq.
  rewrite Join_ind_beta_jglue.
  apply eisretr.
Qed.

(** A square-oriented double recursor. *)
Section Rec2Sq.
  Context {A B C D P : Type}
    (P_AC : A -> C -> P) (P_AD : A -> D -> P)
    (P_BC : B -> C -> P) (P_BD : B -> D -> P)
    (P_gAx : forall a c d, P_AC a c = P_AD a d)
    (P_gBx : forall b c d, P_BC b c = P_BD b d)
    (P_gxC : forall c a b, P_AC a c = P_BC b c)
    (P_gxD : forall d a b, P_AD a d = P_BD b d)
    (P_g : forall a b c d,
      P_gAx a c d @ P_gxD d a b
        = P_gxC c a b @ P_gBx b c d).

  Local Definition rec2sq_rowA (a : A) : Join C D -> P
    := Join_rec (P_AC a) (P_AD a) (P_gAx a).

  Local Definition rec2sq_rowB (b : B) : Join C D -> P
    := Join_rec (P_BC b) (P_BD b) (P_gBx b).

  Local Definition rec2sq_inner_betaA
    (a : A) (c : C) (d : D)
    : ap (rec2sq_rowA a) (jglue c d) = P_gAx a c d
    := Join_rec_beta_jglue _ _ _ c d.

  Local Definition rec2sq_inner_betaB
    (b : B) (c : C) (d : D)
    : ap (rec2sq_rowB b) (jglue c d) = P_gBx b c d
    := Join_rec_beta_jglue _ _ _ c d.

  (** Rather than merely retyping the prescribed boundary square, retain
      the witnessing cube.  This is the coherence that an ordinary
      [Join_rec2] computation rule discards. *)
  Definition Join_rec2_sq_Hglue_and_cube
    (a : A) (b : B) (c : C) (d : D)
    : { s : PathSquare (P_gxC c a b) (P_gxD d a b)
            (ap (rec2sq_rowA a) (jglue c d))
            (ap (rec2sq_rowB b) (jglue c d)) &
        PathCube
          (sq_refl_h (P_gxC c a b))
          (sq_refl_h (P_gxD d a b))
          s
          (sq_tr (sq_path (P_g a b c d)))
          (sq_1G (rec2sq_inner_betaA a c d))
          (sq_1G (rec2sq_inner_betaB b c d)) }.
  Proof.
    apply cu_fill_top.
  Defined.

  Definition Join_rec2_sq_Hglue (a : A) (b : B) (c : C) (d : D)
    : PathSquare (P_gxC c a b) (P_gxD d a b)
        (ap (rec2sq_rowA a) (jglue c d))
        (ap (rec2sq_rowB b) (jglue c d))
    := (Join_rec2_sq_Hglue_and_cube a b c d).1.

  Definition Join_rec2_sq_Hglue_cube
    (a : A) (b : B) (c : C) (d : D)
    : PathCube
        (sq_refl_h (P_gxC c a b))
        (sq_refl_h (P_gxD d a b))
        (Join_rec2_sq_Hglue a b c d)
        (sq_tr (sq_path (P_g a b c d)))
        (sq_1G (rec2sq_inner_betaA a c d))
        (sq_1G (rec2sq_inner_betaB b c d))
    := (Join_rec2_sq_Hglue_and_cube a b c d).2.

  Local Definition rec2sq_cross (a : A) (b : B)
    : rec2sq_rowA a == rec2sq_rowB b
    := Join_ind_FlFr_sq (rec2sq_rowA a) (rec2sq_rowB b)
         (fun c => P_gxC c a b) (fun d => P_gxD d a b)
         (Join_rec2_sq_Hglue a b).

  Definition Join_rec2_sq : Join A B -> Join C D -> P
    := fun x y => Join_rec
      (fun a => rec2sq_rowA a y)
      (fun b => rec2sq_rowB b y)
      (fun a b => rec2sq_cross a b y) x.

  Definition Join_rec2_sq_beta_first_left
    (a : A) (b : B) (c : C)
    : ap (fun x => Join_rec2_sq x (joinl c)) (jglue a b)
      = P_gxC c a b.
  Proof.
    exact (Join_rec_beta_jglue _ _ _ a b).
  Defined.

  Definition Join_rec2_sq_beta_first_right
    (a : A) (b : B) (d : D)
    : ap (fun x => Join_rec2_sq x (joinr d)) (jglue a b)
      = P_gxD d a b.
  Proof.
    exact (Join_rec_beta_jglue _ _ _ a b).
  Defined.

  Definition Join_rec2_sq_beta_second_left
    (a : A) (c : C) (d : D)
    : ap (Join_rec2_sq (joinl a)) (jglue c d) = P_gAx a c d
    := rec2sq_inner_betaA a c d.

  Definition Join_rec2_sq_beta_second_right
    (b : B) (c : C) (d : D)
    : ap (Join_rec2_sq (joinr b)) (jglue c d) = P_gBx b c d
    := rec2sq_inner_betaB b c d.

  Local Definition rec2sq_outer_beta
    (a : A) (b : B) (y : Join C D)
    : ap (fun x => Join_rec2_sq x y) (jglue a b)
      = rec2sq_cross a b y
    := Join_rec_beta_jglue _ _ _ a b.

  Definition Join_rec2_sq_beta_cube_top
    (a : A) (b : B) (c : C) (d : D)
    : PathCube
        (sq_G1 (Join_rec2_sq_beta_first_left a b c))
        (sq_G1 (Join_rec2_sq_beta_first_right a b d))
        (sq_ap011 Join_rec2_sq (jglue a b) (jglue c d))
        (Join_rec2_sq_Hglue a b c d)
        (sq_refl_v (ap (rec2sq_rowA a) (jglue c d)))
        (sq_refl_v (ap (rec2sq_rowB b) (jglue c d))).
  Proof.
    unfold sq_ap011.
    refine (cu_GGGGGG _ _ 1 _ _ _
      (cu_ds (dp_apD_nat_v (rec2sq_outer_beta a b) (jglue c d)))).
    - reflexivity.
    - reflexivity.
    - exact (Join_ind_FlFr_sq_beta _ _ _ _ _ c d).
    - exact (sq_ap_refl_v _ _) .
    - exact (sq_ap_refl_v _ _) .
  Defined.

  Definition Join_rec2_sq_beta_cube
    (a : A) (b : B) (c : C) (d : D)
    : PathCube
        (sq_G1 (Join_rec2_sq_beta_first_left a b c))
        (sq_G1 (Join_rec2_sq_beta_first_right a b d))
        (sq_ap011 Join_rec2_sq (jglue a b) (jglue c d))
        (sq_tr (sq_path (P_g a b c d)))
        (sq_1G (Join_rec2_sq_beta_second_left a c d))
        (sq_1G (Join_rec2_sq_beta_second_right b c d)).
  Proof.
    refine (cu_GGGGGG _ _ 1 1 _ _
      (cu_concat_fb (Join_rec2_sq_beta_cube_top a b c d)
        (Join_rec2_sq_Hglue_cube a b c d))).
    - apply sq_concat_h_G1_refl.
    - apply sq_concat_h_G1_refl.
    - apply sq_concat_v_refl_1G.
    - apply sq_concat_v_refl_1G.
  Defined.

End Rec2Sq.
