(** A projective attachment from a family with two-sided translations.

    Let [F] be a family over [B], and let [G] act on every fibre.  We use
    only the following two conditions: fixing a point of a fibre gives an
    equivalence from [G] to that fibre, and fixing an element of [G] gives
    an equivalence of that fibre.  No multiplication, associator, unit,
    connectivity, or truncation assumption is made in this generic step.

    The cofiber of the projection of [F] carries an extended family,
    with fibre [G] over the new cone point.  The total space of the
    extended family is the join of the old total space and [G]. *)

From HoTT Require Import Basics Types HFiber Colimits.Pushout Homotopy.Join.Core.

Unset Allow StrictProp.
Local Open Scope path_scope.

Section ProjectiveStep.
  Context `{Univalence}.
  Context {B G : Type} (F : B -> Type).
  Context (action : forall b : B, F b -> G -> F b).
  Context (action_left : forall (b : B) (u : F b),
    IsEquiv (action b u)).
  Context (action_right : forall (b : B) (g : G),
    IsEquiv (fun u : F b => action b u g)).

  (** This orientation puts the new cone point on the left and the old
      base on the right. *)
  Definition projective_base : Type
    := Pushout (fun _ : sig F => tt) (@pr1 B F).

  Definition projective_base_inclusion : B -> projective_base
    := pushr.

  Definition projective_cone : projective_base
    := pushl tt.

  Definition projective_descent
    : poDescent (fun _ : sig F => tt) (@pr1 B F).
  Proof.
    snapply Build_poDescent.
    - exact (fun _ => G).
    - exact F.
    - intros [b u].
      exact (Build_Equiv _ _ (action b u) (action_left b u)).
  Defined.

  Definition projective_family : projective_base -> Type
    := fam_podescent projective_descent.

  Definition projective_family_at_base (b : B)
    : projective_family (projective_base_inclusion b) = F b
    := idpath.

  Definition projective_family_at_cone
    : projective_family projective_cone = G
    := idpath.

  Definition projective_family_glue (e : sig F) (g : G)
    : transport projective_family (pglue e) g = action e.1 e.2 g
    := transport_fam_podescent_pglue projective_descent e g.

  (** After flattening, the middle of the span is [sig F * G].
      Switching the coordinates and applying the right translations is
      an equivalence, and turns both maps into the join projections. *)
  Definition projective_span_equiv
    : { e : sig F & G } <~> (G * sig F).
  Proof.
    refine (equiv_sigma_prod0 G (sig F) oE _
      oE equiv_sigma_symm0 (sig F) G).
    apply equiv_functor_sigma_id; intro g.
    apply equiv_functor_sigma_id; intro b.
    exact (Build_Equiv _ _ (fun u : F b => action b u g)
      (action_right b g)).
  Defined.

  Definition projective_span_equiv_beta (b : B) (u : F b) (g : G)
    : projective_span_equiv ((b; u); g) = (g, (b; action b u g))
    := idpath.

  Definition projective_cone_total_equiv : { _ : Unit & G } <~> G.
  Proof.
    snapply equiv_adjointify.
    - exact pr2.
    - exact (fun g => (tt; g)).
    - intro g; reflexivity.
    - intros [[] g]; reflexivity.
  Defined.

  Definition projective_total_join_left
    : sig projective_family <~> Join G (sig F).
  Proof.
    refine (_ oE equiv_pod_flatten projective_descent).
    unfold Join.
    srefine (equiv_pushout projective_span_equiv
      projective_cone_total_equiv (equiv_idmap (sig F)) _ _).
    - intros [[b u] g]; reflexivity.
    - intros [[b u] g]; reflexivity.
  Defined.

  Definition projective_total_join
    : sig projective_family <~> Join (sig F) G
    := equiv_join_sym _ _ oE projective_total_join_left.

  Definition projective_total_inclusion : sig F -> sig projective_family
    := fun e => exist projective_family (projective_base_inclusion e.1) e.2.

  Definition projective_total_join_inclusion (e : sig F)
    : projective_total_join (projective_total_inclusion e) = joinl e.
  Proof.
    destruct e; reflexivity.
  Defined.

  Definition projective_total_join_cone (g : G)
    : projective_total_join (exist projective_family projective_cone g)
      = @joinr (sig F) G g.
  Proof.
    exact (@idpath (Join (sig F) G) (joinr g)).
  Defined.

  (** A chosen element of [G] supplies an explicit nullhomotopy of the
      old total space inside the new one.  This is useful information
      for an eventual tower; no infinite-stage assertion is used here. *)
  Definition projective_total_inclusion_null (g0 : G)
    : projective_total_inclusion ==
      (fun _ => exist projective_family projective_cone g0).
  Proof.
    intro e.
    apply (equiv_inj projective_total_join).
    rewrite projective_total_join_inclusion, projective_total_join_cone.
    exact (jglue e g0).
  Defined.

  Definition projective_projection : Join (sig F) G -> projective_base
    := pr1 o projective_total_join^-1.

  Definition projective_projection_fiber (z : projective_base)
    : hfiber projective_projection z <~> projective_family z.
  Proof.
    refine ((hfiber_fibration z projective_family)^-1 oE _).
    exact (equiv_functor_hfiber (f := projective_projection) (g := pr1)
      (h := projective_total_join^-1%equiv) (k := equiv_idmap _)
      (fun _ => idpath) z).
  Defined.

  (** The old total space may be presented by an equivalent type [T].
      In particular, [T] may be a sphere and [projection] the exact Hopf
      map used by a client.  The new base below is the literal cofiber
      of that map, not merely an unspecified equivalent type. *)
  Section PresentedTotal.
    Context {T : Type} (projection : T -> B).
    Context (total_equiv : T <~> sig F).
    Context (projection_commutes : projection == pr1 o total_equiv).

    Definition projective_presented_base : Type
      := Pushout (fun _ : T => tt) projection.

    Definition projective_presented_base_equiv
      : projective_presented_base <~> projective_base.
    Proof.
      srefine (equiv_pushout total_equiv (equiv_idmap Unit)
        (equiv_idmap B) _ _).
      - intro t; reflexivity.
      - exact projection_commutes.
    Defined.

    Definition projective_presented_family
      : projective_presented_base -> Type
      := projective_family o projective_presented_base_equiv.

    Definition projective_presented_family_at_base (b : B)
      : projective_presented_family (pushr b) = F b
      := idpath.

    Definition projective_presented_family_at_cone
      : projective_presented_family (pushl tt) = G
      := idpath.

    Definition projective_presented_total_join
      : sig projective_presented_family <~> Join T G
      := equiv_functor_join total_equiv^-1%equiv (equiv_idmap G)
        oE projective_total_join
        oE equiv_functor_sigma_pb projective_presented_base_equiv.

    Definition projective_presented_projection
      : Join T G -> projective_presented_base
      := pr1 o projective_presented_total_join^-1.

    Definition projective_presented_projection_fiber
      (z : projective_presented_base)
      : hfiber projective_presented_projection z
        <~> projective_presented_family z.
    Proof.
      refine ((hfiber_fibration z projective_presented_family)^-1 oE _).
      exact (equiv_functor_hfiber
        (f := projective_presented_projection) (g := pr1)
        (h := projective_presented_total_join^-1%equiv)
        (k := equiv_idmap _) (fun _ => idpath) z).
    Defined.
  End PresentedTotal.
End ProjectiveStep.

Arguments projective_base {B} F.
Arguments projective_base_inclusion {B} F _.
Arguments projective_cone {B} F.
