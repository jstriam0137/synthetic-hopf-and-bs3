From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Classes.interfaces Require Import canonical_names.
From HoTT.Cubical Require Import DPath PathSquare.
From HoTT.Homotopy Require Import CayleyDickson HSpace HSpaceS1 Hopf
  Join Suspension.
From HoTT.Spaces Require Import Spheres.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section CircleImaginaroid.
  Context `{Univalence}.

  (** Reflection of the zero-sphere induces complex conjugation on its
      suspension. Composing with reflection of the suspension gives a
      half-turn, homotopic to the identity. *)
  Local Definition real_neg : Negate (Sphere 0) := susp_neg Empty.
  Local Definition complex_conj := conjugate_susp (Sphere 0) real_neg.
  Local Definition complex_neg := negate_susp (Sphere 0) real_neg.
  Local Definition circle_generator : @North (Sphere 0) = North
    := merid North @ (merid South)^.

  Local Definition complex_neg_id (z : Sphere 1) : complex_neg z = z :=
    ap (susp_neg _) (susp_neg_stable Empty z) @ susp_neg_inv _ z.

  Local Lemma conjugate_generator :
    ap complex_conj circle_generator = circle_generator^.
  Proof.
    unfold complex_conj, conjugate_susp, circle_generator.
    rewrite ap_pp, ap_V, !functor_susp_beta_merid, inv_pp, inv_V.
    reflexivity.
  Defined.

  Local Lemma ap_multiply_conjugate {x y : Sphere 1} (p : x = y) :
    ap (fun z => sgop_s1 (complex_conj z) z) p =
      ap (fun z => sgop_s1 z x) (ap complex_conj p)
        @ ap (sgop_s1 (complex_conj y)) p.
  Proof. destruct p. reflexivity. Defined.

  Local Lemma complex_left_inverse :
    LeftInverse sgop_s1 complex_conj North.
  Proof.
    (** Based circle induction reduces the inverse law to cancellation of
        the inverse generator with the generator. *)
    srapply Sph1_ind.
    - reflexivity.
    - apply dp_paths_Fl.
      rewrite concat_p1.
      apply moveR_V1. rewrite concat_p1. symmetry.
      change (ap (fun z => sgop_s1 (complex_conj z) z) circle_generator = 1).
      rewrite ap_multiply_conjugate, conjugate_generator.
      change (ap (fun z => Sph1_rec _ North (s1_turn North) z)
                circle_generator^ @ ap idmap circle_generator = 1).
      rewrite ap_idmap, ap_V. unfold circle_generator. rewrite Sph1_rec_beta_loop.
      apply concat_Vp.
  Defined.

  Local Lemma complex_conj_distr : DistrOpp sgop_s1 complex_conj.
  Proof.
    intros x y.
    apply (@equiv_inj _ _ (fun z => sgop_s1 z (sgop_s1 x y))
             (@isequiv_hspace_right_op _ (psphere 1) hspace_s1 _ (sgop_s1 x y))).
    rewrite complex_left_inverse.
    symmetry.
    rewrite <- (associative_sgop_s1 (complex_conj y) (complex_conj x)
       (sgop_s1 x y)).
    rewrite (associative_sgop_s1 (complex_conj x) x y).
    rewrite complex_left_inverse, leftidentity_s1.
    apply complex_left_inverse.
  Defined.

  Local Instance real_imaginaroid : CayleyDicksonImaginaroid (Sphere 0).
  Proof.
    snapply Build_CayleyDicksonImaginaroid.
    - exact real_neg.
    - exact (susp_neg_inv Empty).
    - exact hspace_s1.
    - intros x y. exact (ap (sgop_s1 x) (complex_neg_id y)
                          @ (complex_neg_id (sgop_s1 x y))^).
    - exact complex_left_inverse.
    - exact complex_conj_distr.
  Defined.

  Local Definition join_circle_hspace :
    IsHSpace (pjoin (psphere 1) (psphere 1)) :=
    @hspace_cdi_susp_assoc (Sphere 0) real_imaginaroid associative_sgop_s1.

  Local Definition join_circles_sphere3 :
    pjoin (psphere 1) (psphere 1) <~>* psphere 3.
  Proof.
    snapply Build_pEquiv'.
    - exact (equiv_join_sphere 2 2).
    - reflexivity.
  Defined.

  #[export] Instance sphere3_hspace : IsHSpace (psphere 3) :=
    @ishspace_equiv_hspace _ _ join_circle_hspace join_circles_sphere3^-1*.

End CircleImaginaroid.

Definition quaternionic_hopf `{Univalence} : pFam (psphere 4)
  := hopf_construction (psphere 3).

Definition quaternionic_hopf_fiber `{Univalence} :
  quaternionic_hopf North <~> Sphere 3 := equiv_idmap.

Definition quaternionic_hopf_total `{Univalence} :
  psigma quaternionic_hopf <~>* psphere 7.
Proof.
  refine (_ o*E pequiv_hopf_total_join (psphere 3)).
  snapply Build_pEquiv'.
  - exact (equiv_join_sphere 4 4).
  - reflexivity.
Defined.
