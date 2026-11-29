(** Rectangular clutching needs one family of equivalences.

    Given [clutch : A -> (B <~> B)], the suspension of A carries an
    untruncated B-family.  Its total space is the action pushout
    [B <- A * B -> B].  It is not asserted to be a join or a sphere.

    The last section proves that a specified nullhomotopy of the
    clutching map trivializes the family, even when its constant value
    is an arbitrary equivalence rather than the identity. *)
From HoTT Require Import Basics Types HFiber Truncations
  Colimits.Pushout Homotopy.Suspension.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.

Section Clutching.
  Context `{Univalence} {A B : Type0} (clutch : A -> (B <~> B)).

  Definition clutching_descent : poDescent (const_tt A) (const_tt A).
  Proof.
    snapply Build_poDescent.
    - exact (fun _ => B).
    - exact (fun _ => B).
    - exact clutch.
  Defined.

  Definition clutching_family : Susp A -> Type
    := fam_podescent clutching_descent.

  Definition clutching_family_north : clutching_family North = B := idpath.
  Definition clutching_family_south : clutching_family South = B := idpath.

  Definition clutching_meridian (a : A)
    : ap clutching_family (merid a) = path_universe_uncurried (clutch a).
  Proof.
    exact (@Pushout_rec_beta_pglue A Unit Unit (const_tt A) (const_tt A) Type
      (fun _ => B) (fun _ => B)
      (fun a => path_universe_uncurried (clutch a)) a).
  Defined.

  Definition clutching_transport (a : A) (b : B)
    : transport clutching_family (merid a) b = clutch a b
    := transport_fam_podescent_pglue clutching_descent a b.

  Definition clutching_total : Type := sig clutching_family.
  Definition clutching_projection : clutching_total -> Susp A := pr1.

  Definition equiv_clutching_fiber (x : Susp A)
    : hfiber clutching_projection x <~> clutching_family x
    := (hfiber_fibration x clutching_family)^-1%equiv.

  Definition equiv_clutching_north_fiber
    : hfiber clutching_projection North <~> B
    := equiv_clutching_fiber North.

  Definition merely_clutching_family (x : Susp A)
    : merely (clutching_family x <~> B).
  Proof.
    simple refine (Susp_ind (fun z => merely (clutching_family z <~> B)) (tr (equiv_idmap B))
      (tr (equiv_idmap B)) _ x).
    intro a. apply path_ishprop.
  Defined.

  Definition merely_clutching_fiber (x : Susp A)
    : merely (hfiber clutching_projection x <~> B).
  Proof.
    refine (Trunc_rec _ (merely_clutching_family x)).
    intro e. exact (tr (e oE equiv_clutching_fiber x)).
  Defined.

  Definition clutching_unit_sigma : { _ : Unit & B } <~> B.
  Proof.
    snapply equiv_adjointify.
    - exact pr2.
    - exact (fun b => (tt; b)).
    - intro b. reflexivity.
    - intros [[] b]. reflexivity.
  Defined.

  Definition clutching_action_pushout : Type
    := Pushout (fun p : A * B => snd p)
      (fun p : A * B => clutch (fst p) (snd p)).

  Definition equiv_clutching_total_action_pushout
    : clutching_total <~> clutching_action_pushout.
  Proof.
    refine (_ oE equiv_pod_flatten clutching_descent).
    refine (equiv_pushout (equiv_sigma_prod0 A B)
      clutching_unit_sigma clutching_unit_sigma _ _).
    - intros [a b]. reflexivity.
    - intros [a b]. reflexivity.
  Defined.

  Section NullClutching.
    Context (constant : B <~> B)
      (null : forall a : A, clutch a = constant).

    Definition null_clutching_family_path (x : Susp A)
      : clutching_family x = B.
    Proof.
      simple refine (Susp_ind (fun z => clutching_family z = B) idpath
        (path_universe_uncurried constant)^ _ x).
      intro a.
      rewrite transport_paths_Fl.
      rewrite concat_p1.
      apply inverse2.
      exact (clutching_meridian a
        @ ap path_universe_uncurried (null a)).
    Defined.

    Definition equiv_null_clutching_family (x : Susp A)
      : clutching_family x <~> B
      := equiv_path _ _ (null_clutching_family_path x).

    Definition equiv_null_clutching_total
      : clutching_total <~> (Susp A * B)
      := equiv_sigma_prod0 (Susp A) B
        oE equiv_functor_sigma_id equiv_null_clutching_family.

    Definition equiv_null_clutching_total_over_base (z : clutching_total)
      : fst (equiv_null_clutching_total z) = clutching_projection z
      := idpath.
  End NullClutching.
End Clutching.

Print Assumptions equiv_clutching_fiber.
Print Assumptions clutching_transport.
Print Assumptions equiv_clutching_total_action_pushout.
Print Assumptions equiv_null_clutching_total.
