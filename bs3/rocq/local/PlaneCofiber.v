From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.WildCat Require Import Core Universe Equiv.
From HoTT.Homotopy Require Import Cofiber Join Suspension.
From HoTT.Spaces Require Import Circle Spheres BAut.Bool.
From HoTT.Universes Require Import BAut TruncType.
Require Import ProjectivePlane.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section PlaneCofiber.
  Context `{Univalence}.
  Local Definition U (X : two_point_sets) : Type := X.1.
  Local Definition J X := Join (U X) (U X).
  Local Definition line := sig J.

  Local Definition marked_contr : Contr (sig U).
  Proof.
    assert (f : forall X, (two_point_origin = X) <~> U X).
    { intro X. symmetry.
      refine (equiv_path_sigma_hprop _ _ oE equiv_path_trunctype _ _ oE _).
      exact (equiv_equiv_inhab_baut_bool_bool true
               (@exist _ (fun T : Type => merely (T = Bool)) (U X)
                 (Trunc_functor (-1) (ap (@trunctype_type 0)) X.2))). }
    pose (c := contr_equiv' _ (equiv_functor_sigma_id f)).
    exact (Build_Contr _ (two_point_origin; true)
             (fun z => @path_contr _ c (two_point_origin; true) z)).
  Defined.

  Local Definition marked_product (Q : two_point_sets -> Type) :
    Q two_point_origin <~> {X : two_point_sets & prod (U X) (Q X)}.
  Proof.
    refine (_ oE (@equiv_contr_sigma _ (fun t : sig U => Q t.1) marked_contr)^-1%equiv).
    make_equiv.
  Defined.

  Local Definition two_eq_dec (X : two_point_sets) : DecidablePaths (U X).
  Proof.
    destruct X as [X hyp]. unfold U. cbn.
    strip_truncations. exact (transport (fun T : HSet => DecidablePaths T) hyp^ decidable_paths_bool).
  Defined.

  Local Definition edge_label X (a b : U X) : Bool :=
    match two_eq_dec X a b with inl _ => true | inr _ => false end.

  Local Definition origin_label a b :
    edge_label two_point_origin a b = if a then b else negb b.
  Proof.
    unfold edge_label.
    pose (q := @path_ishprop (DecidablePaths Bool) _ (two_eq_dec two_point_origin)
                decidable_paths_bool).
    rewrite q. destruct a, b; reflexivity.
  Defined.

  Local Definition label_equiv :
    {X : two_point_sets & prod (U X) (U X)} <~> Bool.
  Proof.
    refine (Build_Equiv _ _ (fun t => edge_label t.1 (fst t.2) (snd t.2)) _).
    apply (@cancelR_isequiv _ _ _ (marked_product U) _ _).
    apply (isequiv_homotopic idmap).
    intro b. exact (origin_label true b)^.
  Defined.

  Local Definition flatten_stage (Q : two_point_sets -> Type) :=
    equiv_sigma_pushout (fun X => U X * Q X)%type U Q
      (fun X => @fst (U X) (Q X)) (fun X => @snd (U X) (Q X)).

  Local Definition collapse_edges :
    Pushout (functor_sigma idmap (fun X => @fst (U X) (U X)))
            (functor_sigma idmap (fun X => @snd (U X) (U X))) <~> Susp Bool.
  Proof.
    refine (equiv_pushout label_equiv (@equiv_contr_unit _ marked_contr)
      (@equiv_contr_unit _ marked_contr) _ _); intros t; reflexivity.
  Defined.

  Local Definition collapse_line : line <~> Susp Bool := collapse_edges oE flatten_stage U.
  Local Definition cover : Join Bool Bool -> line := fun z => (two_point_origin; z).

  Local Definition flatten_cover_edge a b :
    ap (flatten_stage U o cover) (jglue a b) = pglue (two_point_origin; (a,b)).
  Proof. napply Pushout_rec_beta_pglue. Defined.

  Local Definition plane_as_cone : real_projective_plane <~> Cofiber cover.
  Proof.
    refine (_ oE equiv_functor_sigma_id (fun X => equiv_join_powers (U X) 2)).
    refine (_ oE flatten_stage J).
    refine (_ oE pushout_sym).
    refine (equiv_pushout (marked_product J)^-1%equiv equiv_idmap
      (@equiv_contr_unit _ marked_contr) _ _).
    - equiv_intro (marked_product J) z.
      exact (ap cover (eissect (marked_product J) z)^).
    - reflexivity.
  Defined.
  Local Definition read (z : Susp Bool) : Circle :=
    Susp_rec base base (fun b : Bool => if b then loop else 1) z.

  Local Definition susp_change : Susp (Sphere 0) <~> Susp Bool := emap Susp equiv_S0_Bool.

  Local Definition read_equiv : Susp Bool <~> Circle.
  Proof.
    refine (Build_Equiv _ _ read _).
    apply (@cancelR_isequiv _ _ _ susp_change _ _).
    apply (isequiv_homotopic S1_to_Circle).
    snapply Susp_ind_FlFr; try reflexivity.
    intro x. apply equiv_p1_1q.
    change (ap S1_to_Circle (merid x) = ap (read o functor_susp S0_to_Bool) (merid x)).
    rewrite (ap_compose (functor_susp S0_to_Bool) read), functor_susp_beta_merid.
    unfold S1_to_Circle, read. rewrite !Susp_rec_beta_merid. reflexivity.
  Defined.

  Local Definition to_square : Circle <~> Join Bool Bool :=
    (equiv_join_susp Bool)^-1 oE
      susp_change oE equiv_S1_Circle^-1.

  Local Definition square_generator :=
    zigzag true false true @ (zigzag true false false)^.

  Local Lemma to_square_loop : ap to_square loop = square_generator.
  Proof.
    change (ap (susp_to_join Bool o functor_susp S0_to_Bool o Circle_to_S1) loop = square_generator).
    rewrite (ap_compose Circle_to_S1 (susp_to_join Bool o functor_susp S0_to_Bool)),
            (ap_compose (functor_susp S0_to_Bool) (susp_to_join Bool)).
    unfold Circle_to_S1. rewrite Circle_rec_beta_loop.
    rewrite ap_pp, ap_V, !functor_susp_beta_merid.
    unfold susp_to_join. rewrite ap_pp, ap_V, !Susp_rec_beta_merid.
    reflexivity.
  Defined.

  Local Definition project_square := read o collapse_line o cover.

  Local Lemma project_edge a b :
    ap project_square (jglue a b) = if (if a then b else negb b) then loop else 1.
  Proof.
    change (ap (read o (collapse_edges o (flatten_stage U o cover))) (jglue a b)
            = if (if a then b else negb b) then loop else 1).
    rewrite (ap_compose _ read), (ap_compose (flatten_stage U o cover) collapse_edges).
    rewrite flatten_cover_edge.
    lhs napply ap.
    1: exact (equiv_pushout_pglue label_equiv (@equiv_contr_unit _ marked_contr)
                (@equiv_contr_unit _ marked_contr) (fun _ => 1) (fun _ => 1)
                (two_point_origin; (a,b))).
    rewrite concat_1p, concat_p1.
    change (ap read (merid (edge_label two_point_origin a b)) =
            if (if a then b else negb b) then loop else 1).
    unfold read. rewrite Susp_rec_beta_merid, origin_label. reflexivity.
  Defined.
  Local Definition double := Circle_rec Circle base (loop @ loop).

  Local Definition winds_twice : project_square o to_square == double.
  Proof.
    snapply Circle_ind. 1: reflexivity.
    transport_paths FlFr. apply equiv_p1_1q.
    rewrite (ap_compose to_square project_square), to_square_loop.
    unfold square_generator, zigzag.
    repeat rewrite ap_pp. repeat rewrite ap_V. repeat rewrite ap_pp.
    repeat rewrite ap_V. rewrite !project_edge. cbn.
    unfold double. rewrite Circle_rec_beta_loop.
    hott_simpl.
  Defined.

  Local Definition cone_comparison : Cofiber double <~> Cofiber cover.
  Proof.
    refine (equiv_pushout to_square (read_equiv oE collapse_line)^-1%equiv equiv_idmap _ _).
    - intro z. apply (equiv_inj (read_equiv oE collapse_line)).
      exact (eisretr (read_equiv oE collapse_line) _ @ (winds_twice z)^).
    - reflexivity.
  Defined.

  Definition projective_plane_double_cofiber :
    real_projective_plane <~>* [Cofiber double, cf_apex double].
  Proof.
    snapply Build_pEquiv'.
    - exact (cone_comparison^-1 oE plane_as_cone).
    - apply (equiv_inj cone_comparison).
      exact (eisretr cone_comparison _).
  Defined.
End PlaneCofiber.
