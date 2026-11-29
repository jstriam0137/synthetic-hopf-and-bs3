From HoTT Require Import Basics Types Pointed Colimits.Pushout Spaces.Spheres
  Homotopy.Cofiber Homotopy.Join Truncations.
Require Import HopfStage ProjectiveStep.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section HopfObstruction.
  Context `{Univalence}.
  Local Notation S3 := (psphere 3).
  Local Notation E := (psigma quaternionic_hopf).

  (** Each point of the total space marks a point in its own fiber. *)
  Definition hopf_marked_fiber : E ->* [pType, S3]
    := Build_pMap (fun e => [quaternionic_hopf e.1, e.2]) idpath.

  Definition hopf_pointed_charts :=
    forall (b : psphere 4) (x : quaternionic_hopf b),
      [quaternionic_hopf b, x] <~>* S3.

  Local Definition pointed_null_from_free {X Y : pType} (f : X ->* Y)
    (h : forall x, f x = point Y) : f = pconst.
  Proof.
    apply path_pforall.
    refine (@Build_pHomotopy X (pfam_const Y) f pconst
      (fun x => (h x @ (h (@point _ (ispointed_type X)))^) @ point_eq f) _).
    cbn. rewrite concat_pV, concat_1p, concat_p1. reflexivity.
  Defined.

  Local Definition charts_iff_marked_null
    : hopf_pointed_charts <-> (hopf_marked_fiber = pconst).
  Proof.
    split.
    - intro c. apply pointed_null_from_free.
      intros [b x]. exact (path_ptype (c b x)).
    - intros p b x.
      exact (pequiv_path (ap (fun f : E ->* [pType,S3] => f (b;x)) p)).
  Defined.

  (** Changing the basepoint of the mapping space from the constant map
      to the identity corresponds to translating a triple loop. *)
  Local Definition maps_at_identity
    : [S3 ->* S3, pmap_idmap] <~>* iterated_loops 3 S3.
  Proof.
    pose (e := pmap_from_psphere_iterated_loops 3 S3).
    pose (u := e pmap_idmap).
    snapply Build_pEquiv'.
    - exact (equiv_concat_r u^ _ oE e).
    - exact (concat_pV u).
  Defined.

  Local Definition loops_pointed_automorphisms
    : loops [S3 <~>* S3, pequiv_pmap_idmap] <~>* loops [S3 ->* S3, pmap_idmap].
  Proof.
    snapply Build_pEquiv'.
    - exact (equiv_path_pequiv' pequiv_pmap_idmap pequiv_pmap_idmap)^-1%equiv.
    - reflexivity.
  Defined.

  Local Definition loops_pointed_universe
    : loops [pType, S3] <~>* [S3 <~>* S3, pequiv_pmap_idmap].
  Proof.
    snapply Build_pEquiv'.
    - exact (equiv_path_ptype S3 S3)^-1%equiv.
    - reflexivity.
  Defined.

  (** The sphere that maps into the universe of small pointed types is
      presented one universe higher than the fibers themselves. *)
  Local Definition resize_sphere@{u v +} (n : nat)
    : psphere@{u} n <~>* psphere@{v} n.
  Proof.
    induction n as [|n IH].
    - exact (pequiv_S0_Bool^-1* o*E pequiv_S0_Bool).
    - snapply Build_pEquiv'.
      + exact (equiv_pushout IH (equiv_idmap Unit) (equiv_idmap Unit)
                 (fun _ => 1) (fun _ => 1)).
      + reflexivity.
  Defined.

  Local Definition precompose_large {X Y Z : pType} (e : X <~>* Y)
    : (Y ->** Z) <~>* (X ->** Z).
  Proof.
    snapply Build_pEquiv'.
    - refine (issig_pmap X Z oE _ oE (issig_pmap Y Z)^-1%equiv).
      refine (equiv_functor_sigma' (equiv_precompose' e) _).
      exact (fun f => equiv_concat_l (ap f (point_eq e)) _).
    - apply pointed_null_from_free. intro x. reflexivity.
  Defined.

  Local Definition marked_fiber_coordinates
    : (E ->** [pType,S3]) <~>* iterated_loops 9 S3.
  Proof.
    refine (_ o*E precompose_large quaternionic_hopf_total^-1*).
    refine (_ o*E precompose_large (resize_sphere 7)).
    refine (_ o*E pmap_from_psphere_iterated_loops 7 [pType,S3]).
    refine (_ o*E unfold_iterated_loops' 6 [pType,S3]).
    refine (_ o*E pequiv_fmap_iterated_loops 6 loops_pointed_universe).
    exact (pequiv_fmap_iterated_loops 6 maps_at_identity
       o*E pequiv_fmap_iterated_loops 5 loops_pointed_automorphisms).
  Defined.

  Definition hopf_chart_obstruction : iterated_loops 9 S3
    := marked_fiber_coordinates hopf_marked_fiber.

  Local Definition equiv_path_to_point {X Y : pType} (e : X <~>* Y) (x : X)
    : (x = @point _ (ispointed_type X)) <~> (e x = @point _ (ispointed_type Y))
    := equiv_concat_r (point_eq e) _ oE equiv_ap' e _ _.

  Local Definition iff_after_equiv {C D F : Type} (a : C <-> D) (e : D <~> F)
    : C <-> F := (fun c => e (fst a c), fun f => snd a (equiv_inverse e f)).

  (** A path from this ninth loop to the constant loop supplies exactly
      the existence criterion for pointed charts on the Hopf family. *)
  Definition hopf_charts_iff_obstruction_vanishes
    : hopf_pointed_charts <-> (hopf_chart_obstruction = point (iterated_loops 9 S3)).
  Proof.
    exact (iff_after_equiv charts_iff_marked_null
      (equiv_path_to_point marked_fiber_coordinates hopf_marked_fiber)).
  Defined.

  Section NextStage.
    Context (vanishes : hopf_chart_obstruction = point (iterated_loops 9 S3)).
    Local Definition charts_from_vanishing : hopf_pointed_charts
      := snd hopf_charts_iff_obstruction_vanishes vanishes.
    Local Definition attaching_chart (b : psphere 4) (x : quaternionic_hopf b)
      : quaternionic_hopf b <~> S3 := charts_from_vanishing b x.

    Definition hopf_next_family : Cofiber (@pr1 _ quaternionic_hopf) -> Type
      := projective_extension quaternionic_hopf attaching_chart.

    Definition hopf_next_total : sig hopf_next_family <~> Sphere 11.
    Proof.
      assert (IsConnected 0 S3) by exact (isconnected_pred_add 0 0 S3).
      refine (equiv_join_sphere 8 4 oE
              equiv_functor_join quaternionic_hopf_total (equiv_idmap _) oE _).
      apply (projective_extension_total quaternionic_hopf attaching_chart
        (point S3) (fun b x => point_eq (charts_from_vanishing b x))).
    Defined.
  End NextStage.
End HopfObstruction.
