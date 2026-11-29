(** Restriction to the bottom and evaluation at a single fibre in degree
    equal to the fibre rank.  Both maps are constructed on the given family. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations
  Modalities.ReflectiveSubuniverse Colimits.Pushout Homotopy.Suspension
  Homotopy.EMSpace Spaces.Spheres Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
Require Import ThomCup ThomOrientation ThomIsomorphism.

Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Definition forget_pointed_classes `{Univalence} (X Y : pType)
  (simply_connected : IsConnected (Tr 1) Y)
  : Tr 0 (X ->* Y) <~> Tr 0 (X -> Y).
Proof.
  refine (_ oE Trunc_functor_equiv 0 (issig_pmap X Y)^-1%equiv).
  refine (Build_Equiv _ _ (Trunc_functor 0 pr1) _).
Defined.

Definition euler_restriction `{Univalence} {A B : Type} (p : A -> B)
  (Y : pType) (n : trunc_index) (truncated : IsTrunc n Y)
  (high_bottom : IsConnMap (Tr n) (pushr' (const_tt A) p))
  (simply_connected : IsConnected (Tr 1) Y)
  : Tr 0 (cone_pointed p ->* Y) <~> Tr 0 (B -> Y) :=
  Trunc_functor_equiv 0 (@equiv_o_conn_map (Tr n) _ _ _ _ high_bottom
    (fun _ => Y) (fun _ => truncated)) oE
  forget_pointed_classes (cone_pointed p) Y simply_connected.

Definition section_evaluation `{Univalence} (B : pType) (simply_connected : IsConnected (Tr 1) B)
  (P : B -> Type) (sets : forall b, IsHSet (P b))
  : (forall b, P b) <~> P (point B).
Proof.
  srapply (equiv_adjointify (fun s : forall b, P b => s (point B)) (@conn_point_elim _ 0 B simply_connected P sets)).
  - exact (@conn_point_elim_comp _ 0 B simply_connected P sets).
  - intro s. apply path_forall.
    refine (@conn_point_elim _ 0 B simply_connected
      (fun b => conn_point_elim 0 P (s (point B)) b = s b) _ _).
    exact (@conn_point_elim_comp _ 0 B simply_connected P sets _).
Defined.

Section Euler.
  Context `{Univalence} (k : nat) {A : Type@{Set}} (B : pType@{Set}) (p : A -> B)
    (spherical : forall b, merely (hfiber p b <~> Sphere@{Set} k))
    (base_chart : hfiber p (point B) <~> Sphere@{Set} k)
    (connected_base : IsConnected (Tr 1) B).
  Local Notation KZ := K(abgroup_Z, S k).
  Context (connected_coefficients : IsConnected (Tr 1) KZ)
    (high_bottom : IsConnMap (Tr (S k)) (pushr' (const_tt A) p)).

  Definition standard_forms_to_euler :
    fibre_representatives KZ (Sphere@{Set} k) <~> Tr 0 (B -> KZ).
  Proof.
    refine (euler_restriction p KZ (S k) _ high_bottom connected_coefficients oE
      Trunc_functor_equiv 0 (equiv_assemble_thom p KZ) oE _).
    pose (fibre_sets := fibre_orientations_are_sets k B (hfiber p) spherical).
    refine (equiv_tr 0 _ oE (section_evaluation B connected_base _ fibre_sets)^-1%equiv oE _).
    exact (equiv_transport (fibre_representatives KZ)
      (path_universe_uncurried base_chart^-1%equiv)).
  Defined.

  Definition standard_forms_to_euler_beta
    (alpha : fibre_representatives KZ (Sphere@{Set} k))
    : standard_forms_to_euler alpha =
      tr (fun b => orient_from_standard k B (hfiber p) spherical base_chart connected_base alpha b South).
  Proof. reflexivity. Defined.

  Local Definition fibre_postcompose {F : Type} (c : KZ ->* KZ)
    (a : fibre_representatives KZ F) : fibre_representatives KZ F := c o* a.

  Local Definition transport_postcompose {F G : Type} (r : F = G)
    (c : KZ ->* KZ) (a : fibre_representatives KZ F)
    : transport (fibre_representatives KZ) r (fibre_postcompose c a) =
      fibre_postcompose c (transport (fibre_representatives KZ) r a).
  Proof. destruct r; reflexivity. Defined.

  Definition orient_postcompose (alpha : fibre_representatives KZ (Sphere@{Set} k))
    (c : KZ ->* KZ) : forall b,
    orient_from_standard k B (hfiber p) spherical base_chart connected_base (c o* alpha) b =
    c o* orient_from_standard k B (hfiber p) spherical base_chart connected_base alpha b.
  Proof.
    refine (@conn_point_elim _ 0 B connected_base (fun b => _) _ _).
    { intro b. pose proof (fibre_orientations_are_sets k B (hfiber p) spherical b). exact _. }
    rewrite !orient_from_standard_base. apply transport_postcompose.
  Defined.

  (** A universal fundamental representative of the standard sphere gives a
      universal Euler class on the base: every degree-rank cohomology class
      of the base is obtained from it by a unique coefficient endomorphism. *)
  Definition euler_generating (alpha : fibre_representatives KZ (Sphere@{Set} k))
    (fundamental : IsEquiv (fun c : KZ ->* KZ => c o* alpha))
    : IsEquiv (fun c : KZ ->* KZ => @tr 0 _ (fun b =>
      c (orient_from_standard k B (hfiber p) spherical base_chart connected_base alpha b South))).
  Proof.
    refine (isequiv_homotopic (standard_forms_to_euler oE Build_Equiv _ _ _ fundamental) _).
    intro c. refine (standard_forms_to_euler_beta (c o* alpha) @ _).
    apply ap, path_forall. intro b. exact (ap (fun v : fibre_representatives KZ _ => v South)
      (orient_postcompose alpha c b)).
  Defined.
End Euler.

Section UniversalClasses.
  Context `{Funext} {B : Type} {Y : pType}.
  Definition class_endomorphisms (a : B -> Y) (c : Y ->* Y) : Tr 0 (B -> Y) :=
    tr (fun b => c (a b)).

  (** Two such universal classes agree up to a pointed coefficient
      automorphism.  Both the automorphism and its inverse are produced. *)
  Definition universal_classes_differ_by_automorphism (a e : B -> Y)
    (is_a : IsEquiv (class_endomorphisms a)) (is_e : IsEquiv (class_endomorphisms e))
    : {f : Y <~>* Y & class_endomorphisms a f = tr e}.
  Proof.
    pose (f := (class_endomorphisms a)^-1 (tr e)).
    pose (g := (class_endomorphisms e)^-1 (tr a)).
    pose (af := eisretr (class_endomorphisms a) (tr e)).
    pose (eg := eisretr (class_endomorphisms e) (tr a)).
    assert (gf : g o* f = pmap_idmap) .
    { apply (equiv_inj (class_endomorphisms a)).
      exact (ap (@Trunc_functor 0 (B -> Y) (B -> Y) (fun v b => g (v b))) af @ eg). }
    assert (fg : f o* g = pmap_idmap).
    { apply (equiv_inj (class_endomorphisms e)).
      exact (ap (@Trunc_functor 0 (B -> Y) (B -> Y) (fun v b => f (v b))) eg @ af). }
    refine (Build_pEquiv f _; af).
    exact (isequiv_adjointify f g (phomotopy_path fg) (phomotopy_path gf)).
  Defined.
End UniversalClasses.

Definition free_fundamental_class `{Univalence} (X Y : pType)
  (simple : IsConnected (Tr 1) Y) (set_maps : IsHSet (X ->* Y)) (alpha : X ->* Y)
  (universal : IsEquiv (fun c : Y ->* Y => c o* alpha))
  : IsEquiv (class_endomorphisms alpha).
Proof.
  exact (equiv_isequiv (forget_pointed_classes X Y simple oE equiv_tr 0 (X ->* Y) oE
    Build_Equiv _ _ _ universal)).
Defined.
