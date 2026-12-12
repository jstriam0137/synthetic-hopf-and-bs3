(** Marked computations of the first two stable stems.
    In both charts false is zero and true is the displayed generator. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Spaces.Nat.Core
  Homotopy.HomotopyGroup Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT.WildCat Require Import Core Equiv.
From HopfResearch Require Import SphereDegree SuspensionKernel.
Require Export StableSuspension HopfClasses SecondStem.
Require Import WhiteheadParity.
Require HopfStage SuspendedComplexHopf.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Section Marked.
  Context {A B : Group} (e : GroupIsomorphism A B)
    (c : GroupIsomorphism cyclic_two A) (x : A) (p : c true = x).

  Local Definition carry : grp_iso_compose e c true = e x := ap e p.
End Marked.

Local Definition distinct {A : Group} (c : GroupIsomorphism cyclic_two A)
  (x : A) (p : c true = x) : x <> point A.
Proof.
  intro q.
  pose (r := equiv_inj c (p @ q @ (grp_homo_unit c)^)).
  discriminate r.
Defined.

Section LowStems.
  Context `{Univalence}.
  Local Notation S2 := (psphere@{Set} 2).
  Local Notation S3 := (psphere@{Set} 3).
  Local Notation S4 := (psphere@{Set} 4).

  Definition pi4_s3 : GroupIsomorphism cyclic_two (Pi 4 S3) :=
    first_quotient square_even.

  Definition pi4_s3_one : pi4_s3 true = suspended_eta :=
    first_quotient_at_one square_even.

  Definition pi4_s2 : GroupIsomorphism cyclic_two (Pi 4 S2) :=
    grp_iso_compose (hopf_pi 1) pi4_s3.

  Definition pi4_s2_one : pi4_s2 true = hopf_pi 1 suspended_eta :=
    carry _ _ _ pi4_s3_one.

  Definition pi5_s3 : GroupIsomorphism cyclic_two (Pi 5 S3) :=
    grp_iso_compose suspension_four_iso pi4_s2.

  Definition pi5_s3_one : pi5_s3 true = eta_square :=
    carry suspension_four_iso pi4_s2 _ pi4_s2_one @
    suspension_four_beta (hopf_pi 1 suspended_eta) @ eta_square_naturality.

  Definition eta_square_nonzero : eta_square <> point _ :=
    distinct pi5_s3 eta_square pi5_s3_one.

  (** The circle fibres also transfer the square to the two-sphere. *)
  Definition pi5_s2 : GroupIsomorphism cyclic_two (Pi 5 S2) :=
    grp_iso_compose (hopf_pi 2) pi5_s3.

  Definition pi5_s2_one : pi5_s2 true = hopf_pi 2 eta_square :=
    carry (hopf_pi 2) pi5_s3 _ pi5_s3_one.

  (** η₃ is represented by the suspended complex Hopf map. The source
      class is the suspension of the chosen integral generator of S³. *)
  Local Notation sigma_eta := SuspendedComplexHopf.SuspendedComplexHopf.sigma_eta.

  Local Definition suspend_map (p : S3 ->* S2) (z : Pi 3 S3) :
    critical_suspension 0 ((fmap (Pi 3) p : GroupHomomorphism _ _) z) =
    fmap (pPi 4) (@fmap pType pType _ _ psusp _ S3 S2 p) (suspension_hom 2 S3 z) :=
    suspension_hom_natural 2 p z.

  Local Strategy -100 [suspended_eta hopf_generator].
  Definition suspended_eta_map :
    suspended_eta =
    fmap (pPi 4) sigma_eta (suspension_hom 2 S3 (sphere_generator 2)) :=
    suspend_map complex_eta (sphere_generator 2).

  (** The square is the composite Ση ∘ Σ²η on the twice-suspended
      fundamental class, with the same suspension convention. *)
  Local Definition compose_suspensions (f : S4 ->* S3) (z : Pi 4 S4) :
    fmap (pPi 5) f (stable_suspension 1 0 (fmap (pPi 4) f z)) =
    fmap (pPi 5) (f o* (@fmap pType pType _ _ psusp _ S4 S3 f)) (suspension_hom 3 S4 z) :=
    ap (fmap (pPi 5) f) (suspension_hom_natural 3 f z) @
      (fmap_comp (pPi 5) (@fmap pType pType _ _ psusp _ S4 S3 f) f (suspension_hom 3 S4 z))^.

  Definition eta_square_map :
    eta_square =
    fmap (pPi 5) (sigma_eta o* (@fmap pType pType _ _ psusp _ S4 S3 sigma_eta))
      (suspension_hom 3 S4 (suspension_hom 2 S3 (sphere_generator 2))) :=
    ap (fun x => fmap (pPi 5) sigma_eta (stable_suspension 1 0 x)) suspended_eta_map @
    compose_suspensions sigma_eta (suspension_hom 2 S3 (sphere_generator 2)).

  (** The first stem starts at S³. *)
  Definition stable_eta (k : nat) : Pi ((k+1)+1).+2 (psphere (k+1).+2) :=
    stabilize 1 k suspended_eta.

  Definition first_stem (k : nat) :
    GroupIsomorphism cyclic_two (Pi ((k+1)+1).+2 (psphere (k+1).+2)) :=
    grp_iso_compose (stabilize 1 k) pi4_s3.

  Definition first_stem_one (k : nat) : first_stem k true = stable_eta k :=
    carry (stabilize 1 k) pi4_s3 _ pi4_s3_one.

  Definition stable_eta_step (k : nat) : stable_eta (S k) = stable_suspension 1 k (stable_eta k) :=
    stabilize_step 1 k suspended_eta.

  (** The H-space structure gives one extra suspension isomorphism.
      This includes π₅(S³) in the same family as the stable second stem. *)
  Definition pi6_s4 : GroupIsomorphism cyclic_two (Pi 6 S4) :=
    grp_iso_compose (critical_hspace 1 HopfStage.sphere3_hspace) pi5_s3.

  Definition pi6_s4_one : pi6_s4 true = critical_suspension 1 eta_square :=
    carry (critical_hspace 1 HopfStage.sphere3_hspace) pi5_s3 _ pi5_s3_one @
    critical_hspace_map 1 HopfStage.sphere3_hspace eta_square.

  Definition stable_eta_square (k : nat) : Pi ((k+2)+2).+2 (psphere (k+2).+2) :=
    stabilize 2 k (critical_suspension 1 eta_square).

  Definition second_stem (k : nat) :
    GroupIsomorphism cyclic_two (Pi ((k+2)+2).+2 (psphere (k+2).+2)) :=
    grp_iso_compose (stabilize 2 k) pi6_s4.

  Definition second_stem_one (k : nat) : second_stem k true = stable_eta_square k :=
    carry (stabilize 2 k) pi6_s4 _ pi6_s4_one.

  Definition stable_eta_square_step (k : nat) : stable_eta_square (S k) = stable_suspension 2 k (stable_eta_square k) :=
    stabilize_step 2 k (critical_suspension 1 eta_square).

  Definition stable_eta_nonzero (k : nat) : stable_eta k <> point _ :=
    distinct (first_stem k) (stable_eta k) (first_stem_one k).

  Definition stable_eta_square_nonzero (k : nat) : stable_eta_square k <> point _ :=
    distinct (second_stem k) (stable_eta_square k) (second_stem_one k).
End LowStems.
