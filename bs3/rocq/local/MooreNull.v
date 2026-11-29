From HoTT Require Import Basics Types HFiber Pointed Truncations
  Modalities.Modality Colimits.Pushout Homotopy.Cofiber Spaces.Circle.

Local Open Scope path_scope.

(** The degree-two endomorphism of the circle. *)
Definition circle_double : Circle -> Circle
  := Circle_rec Circle base (loop @ loop).

Section MooreNull.
  Context `{Funext} (C : Type).

  (** Squaring loops is the action of precomposition by doubling, in the
      coordinates f |-> (f(base), ap f loop) on the free loop space. *)
  Definition precompose_circle_double
    (square_equiv : forall c : C, IsEquiv (fun p : c = c => p @ p))
    : IsEquiv (fun f : Circle -> C => f o circle_double).
  Proof.
    pose (coordinates := (equiv_Circle_rec C)^-1%equiv).
    apply (@cancelL_isequiv _ _ _ coordinates _ _).
    refine (isequiv_homotopic'
      (equiv_functor_sigma_id
        (fun c : C => Build_Equiv _ _ _ (square_equiv c)) oE coordinates) _).
    intro f.
    refine (path_sigma' (fun c : C => c = c) idpath _).
    change (ap f loop @ ap f loop = ap (f o circle_double) loop).
    rewrite (ap_compose circle_double f loop).
    unfold circle_double. rewrite Circle_rec_beta_loop.
    symmetry. apply ap_pp.
  Defined.

  (** A map out of a cofiber consists of its value on the cone and a
      lift of that constant map under precomposition. *)
  Local Definition cofiber_map_coordinates {A B : Type} (f : A -> B)
    : (Cofiber f -> C) <~>
        {k : Unit -> C & hfiber (fun h : B -> C => h o f) (const (k tt))}.
  Proof.
    refine (_ oE equiv_pushout_unrec f (const_tt A) C).
    refine (equiv_functor_sigma_id (fun k : Unit -> C =>
      equiv_functor_sigma_id (fun h : B -> C =>
        equiv_path_arrow (h o f) (const (k tt)))) oE _).
    make_equiv.
  Defined.

  Definition cofiber_constant_map_equiv {A B : Type} (f : A -> B)
    (precomp_equiv : IsEquiv (fun h : B -> C => h o f))
    : IsEquiv (fun c : C => @const (Cofiber f) C c).
  Proof.
    pose (ev := (equiv_unit_rec C)^-1%equiv oE equiv_sigma_contr _
             oE cofiber_map_coordinates f).
    apply (@cancelL_isequiv _ _ _ ev _ _).
    exact (isequiv_idmap C).
  Defined.

  Definition moore_constant_equiv
    (square_equiv : forall c : C, IsEquiv (fun p : c = c => p @ p))
    : C <~> (Cofiber circle_double -> C)
    := Build_Equiv _ _ _
         (cofiber_constant_map_equiv circle_double (precompose_circle_double square_equiv)).
End MooreNull.

(** Conversely, in a simply connected target every free loop is merely
    constant. Thus the contractible fibers at the constant loops already
    detect invertibility of precomposition by circle doubling. *)
Definition square_equiv_from_moore_null `{Univalence} (C : Type)
  (conn : IsConnected (Tr 1) C) (null : IsEquiv (@const (Cofiber circle_double) C))
  : forall c : C, IsEquiv (fun p : c = c => p @ p).
Proof.
  pose (d := fun f : Circle -> C => f o circle_double).
  pose (data := cofiber_map_coordinates C circle_double).
  pose (F := fun k : Unit -> C => hfiber d (const (k tt))).
  assert (proj : IsEquiv (@pr1 (Unit -> C) F)).
  { apply (@cancelR_isequiv _ _ _ (data o @const (Cofiber circle_double) C)
             _ _).
    exact (isequiv_unit_name C). }
  assert (at_const : forall c : C, Contr (hfiber d (const c))).
  { intro c. refine (contr_equiv' _ (hfiber_fibration (const c) F)^-1%equiv). }
  assert (ed : IsEquiv d).
  { apply isequiv_contr_map. intro f.
    pose (c := f base).
    pose proof (merely_path_is0connected (c = c) (ap f loop) idpath) as r.
    strip_truncations.
    assert (p : f = const c).
    { apply (equiv_inj (equiv_Circle_rec C)^-1%equiv).
      refine (path_sigma' (fun x : C => x = x) idpath _).
      exact (r @ (ap_const loop c)^). }
    exact (transport (fun g => Contr (hfiber d g)) p^ (at_const c)). }
  pose (coordinates := (equiv_Circle_rec C)^-1%equiv).
  refine (@isequiv_from_functor_sigma C (fun c : C => c = c) (fun c : C => c = c)
    (fun c (p : c = c) => p @ p) _).
  apply (@cancelR_isequiv _ _ _ coordinates _ _).
  refine (isequiv_homotopic (coordinates o d) _).
  intro f. refine (path_sigma' (fun c : C => c = c) idpath _).
  change (ap (f o circle_double) loop = ap f loop @ ap f loop).
  rewrite (ap_compose circle_double f loop).
  unfold circle_double. rewrite Circle_rec_beta_loop. apply ap_pp.
Defined.

(** Modal induction into sets suffices to preserve simple connectivity. *)
Definition simply_connected_reflection `{Univalence} (O : Modality)
  (sets_modal : forall X : Type, IsHSet X -> In O X)
  (X : Type) (x0 : X) (conn : IsConnected (Tr 1) X) : IsConnected (Tr 1) (O X).
Proof.
  refine (Build_Contr _ (tr (to O X x0)) _).
  snapply Trunc_ind.
  1: exact _.
  refine (@O_ind O _ _ _ (fun y => tr (to O X x0) = tr y)
    (fun _ => sets_modal _ _) _).
  intro x.
  exact (ap (Trunc_functor 1 (to O X)) (path_contr (tr x0) (tr x))).
Defined.
