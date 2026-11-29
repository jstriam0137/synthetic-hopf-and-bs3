(** The universal property of the Thom space of a map, and its compatibility
    with the relative cup action. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Colimits.Pushout
  Homotopy.Suspension Spaces.Spheres Homotopy.EMSpace Spaces.Int
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
Require Import ThomCup ThomOrientation.

Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Sections.
  Context `{Funext} {A B : Type} (p : A -> B) (Y : pType).

  Local Definition cone_data := {k : B -> Y & forall a, point Y = k (p a)}.

  Local Definition realize_cone (d : cone_data) : cone_pointed p ->* Y :=
    Build_pMap (Pushout_rec Y (fun _ => point Y) d.1 d.2) 1.

  Local Definition read_cone (u : cone_pointed p ->* Y) : cone_data :=
    (u o pushr; fun a => (point_eq u)^ @ ap u (pglue a)).

  Local Definition equiv_realize_cone : cone_data <~> (cone_pointed p ->* Y).
  Proof.
    srapply (equiv_adjointify realize_cone read_cone).
    - intro u. apply path_pforall. srapply Build_pHomotopy.
      + snapply Pushout_ind.
        * intros []; exact (point_eq u)^.
        * intros b; reflexivity.
        * intro a. transport_paths FlFr. unfold realize_cone; cbn beta.
          rewrite Pushout_rec_beta_pglue, concat_p1. reflexivity.
      + symmetry; apply concat_1p.
    - intros [k l]. srapply path_sigma'.
      + reflexivity.
      + cbn. apply path_forall; intro a.
        refine (concat_1p _ @ _). exact (Pushout_rec_beta_pglue Y (fun _ : Unit => point Y) k l a).
  Defined.

  Local Definition fibre_data (F : Type) := {y : Y & forall x : F, point Y = y}.

  Local Definition realize_fibre {F} (d : fibre_data F)
    : fibre_representatives Y F := Build_pMap (Susp_rec (point Y) d.1 d.2) 1.

  Local Definition read_fibre {F} (v : fibre_representatives Y F) : fibre_data F :=
    (v South; fun x => (point_eq v)^ @ ap v (merid x)).

  Local Definition equiv_fibre_data (F : Type) : fibre_data F <~> fibre_representatives Y F.
  Proof.
    srapply (equiv_adjointify realize_fibre read_fibre).
    - intro v. apply path_pforall. srapply Build_pHomotopy.
      + snapply Susp_ind_FlFr.
        * exact (point_eq v)^.
        * reflexivity.
        * intro x. unfold realize_fibre; cbn beta.
          rewrite Susp_rec_beta_merid, concat_p1. reflexivity.
      + symmetry; apply concat_1p.
    - intros [y l]. srapply path_sigma'.
      + reflexivity.
      + cbn. apply path_forall; intro x.
        refine (concat_1p _ @ _). apply Susp_rec_beta_merid.
  Defined.

  Local Definition collect_fibre_data (s : forall b, fibre_data (hfiber p b)) : cone_data :=
    (fun b => (s b).1; fun a => (s (p a)).2 (a;1)).

  Local Definition distribute_cone_data (d : cone_data) (b : B) : fibre_data (hfiber p b).
  Proof.
    exists (d.1 b). intros [a e]. destruct e. exact (d.2 a).
  Defined.

  Local Definition equiv_collect : (forall b, fibre_data (hfiber p b)) <~> cone_data.
  Proof.
    srapply (equiv_adjointify collect_fibre_data distribute_cone_data).
    - intros [k l]; reflexivity.
    - intro s. apply path_forall; intro b. srapply path_sigma'.
      + reflexivity.
      + apply path_forall; intros [a e]. destruct e. reflexivity.
  Defined.

  Definition equiv_assemble_thom :
    (forall b, fibre_representatives Y (hfiber p b)) <~> (cone_pointed p ->* Y).
  Proof.
    refine (Build_Equiv _ _ (assemble_thom_representative p) _).
    refine (isequiv_homotopic (equiv_realize_cone oE equiv_collect oE
      (equiv_functor_forall_id (fun b => (equiv_fibre_data (hfiber p b))^-1%equiv))) _).
    intro s; reflexivity.
  Defined.
End Sections.

Section ThomAction.
  Context `{Funext} {A B X : Type} {Y Z : pType} (p : A -> B)
    (m : X -> (Y ->* Z))
    (u : forall b, fibre_representatives Y (hfiber p b)).

  Definition thom_fibre_action (b : B) (x : X) : fibre_representatives Z (hfiber p b) :=
    m x o* u b.

  Definition assemble_thom_action (a : B -> X)
    : assemble_thom_representative p (fun b => thom_fibre_action b (a b))
      = cofiber_cup_action p m a (assemble_thom_representative p u).
  Proof.
    apply path_pforall. srapply Build_pHomotopy.
    - snapply Pushout_ind.
      + intros []; reflexivity.
      + intros b; reflexivity.
      + intro z. transport_paths FlFr. rewrite concat_1p, concat_p1.
        unfold cofiber_cup_action, assemble_thom_representative; cbn beta.
        rewrite !Pushout_rec_beta_pglue. unfold thom_fibre_action. cbn.
        rewrite (ap_compose (u (p z)) (m (a (p z)))).
        rewrite concat_1p, ap_pp, ap_V, inv_pp, concat_p_pp. reflexivity.
    - reflexivity.
  Defined.

  (** Local equivalences of representatives yield a global equivalence on
      cofiber representatives and on their set truncations. *)
  Definition thom_action_equivalence
    (local_equivalence : forall b, IsEquiv (thom_fibre_action b))
    : (B -> X) <~> (cone_pointed p ->* Z).
  Proof.
    refine (Build_Equiv _ _ (fun a => cofiber_cup_action p m a (assemble_thom_representative p u)) _).
    refine (isequiv_homotopic (equiv_assemble_thom p Z oE equiv_functor_forall_id
      (fun b => Build_Equiv _ _ (thom_fibre_action b) (local_equivalence b))) _).
    exact assemble_thom_action.
  Defined.

  Definition thom_action_on_classes
    (local_equivalence : forall b, IsEquiv (thom_fibre_action b))
    : Tr 0 (B -> X) <~> Tr 0 (cone_pointed p ->* Z) :=
    Trunc_functor_equiv 0 (thom_action_equivalence local_equivalence).
End ThomAction.

Section SphericalThom.
  Context `{Univalence} (k : nat) {X : Type} {Z : pType}.
  Local Notation KZ := K(abgroup_Z, S k).
  Context (m : X -> (KZ ->* Z)) (alpha : fibre_representatives KZ (Sphere@{Set} k)).
  Definition standard_sphere_fibre_action (x : X) : fibre_representatives Z (Sphere@{Set} k) :=
    m x o* alpha.

  Definition fibre_action_in_chart {F : Type@{Set}} (e : F <~> Sphere@{Set} k)
    (standard_equivalence : IsEquiv standard_sphere_fibre_action)
    : IsEquiv (fun x => m x o* transport (fibre_representatives KZ)
      (path_universe_uncurried e^-1%equiv) alpha).
  Proof.
    generalize (path_universe_uncurried e^-1%equiv).
    clear e. intros q. destruct q.
    exact standard_equivalence.
  Defined.

  Context {A : Type@{Set}} (B : pType@{Set}) (p : A -> B)
    (spherical : forall b, merely (hfiber p b <~> Sphere@{Set} k))
    (base_chart : hfiber p (point B) <~> Sphere@{Set} k)
    (connected_base : IsConnected (Tr 1) B).
  Let u := orient_from_standard k B (hfiber p) spherical base_chart connected_base alpha.

  Definition spherical_thom_local_equivalence (standard_equivalence : IsEquiv standard_sphere_fibre_action)
    : forall b, IsEquiv (thom_fibre_action p m u b).
  Proof.
    apply (@conn_point_elim _ 0 B connected_base (fun b => IsEquiv (thom_fibre_action p m u b)) _).
    unfold thom_fibre_action, u. rewrite orient_from_standard_base.
    apply fibre_action_in_chart. exact standard_equivalence.
  Defined.

  Definition spherical_thom_action (standard_equivalence : IsEquiv standard_sphere_fibre_action)
    : Tr 0 (B -> X) <~> Tr 0 (cone_pointed p ->* Z) :=
    thom_action_on_classes p m u (spherical_thom_local_equivalence standard_equivalence).
End SphericalThom.
