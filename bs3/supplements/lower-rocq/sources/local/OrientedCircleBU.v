From HoTT Require Import Basics Types Pointed Truncations HSet.
From HoTT.Homotopy Require Import Suspension Hopf.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.WildCat Require Import Core Equiv Universe.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Module OrientedCircleBU.
Section Forms.
  Context `{Univalence}.

  (** An oriented circle is a type and a component of circle
      parametrizations. Taking set-truncation retains the orientation;
      the parametrization itself is free to rotate. *)
  Definition orientation (X : Type) := Tr 0 (Circle = X).
  Definition BU : pType := [sig orientation, (Circle; tr 1)].

  Definition component {A : Type} (a : A) := {x : A & merely (x = a)}.
  Local Definition component_equiv {A B : Type} (e : A <~> B) (a : A) :
    component a <~> component (e a).
  Proof.
    refine (equiv_functor_sigma' e (fun x => equiv_iff_hprop _ _)).
    - apply Trunc_functor. exact (ap e).
    - apply Trunc_functor. exact (equiv_ap' e x a)^-1.
  Defined.

  Local Definition coordinate_transport {X : Type} (p : Circle = X) :
    transport orientation p (tr 1) = tr p.
  Proof. destruct p. reflexivity. Defined.

  Definition loops_universe_component :
    loops BU <~> component (idpath Circle).
  Proof.
    refine (_ oE (equiv_path_sigma orientation (point BU) (point BU))^-1%equiv).
    refine (equiv_functor_sigma_id (fun p => _)).
    refine ((@equiv_path_Tr _ (-1) _ p (idpath Circle))^-1%equiv oE _).
    exact (equiv_concat_l (coordinate_transport p)^ _).
  Defined.

  Definition loops_automorphisms :
    loops BU <~> component (equiv_idmap Circle) :=
    component_equiv (equiv_equiv_path Circle Circle) (idpath Circle) oE loops_universe_component.

  Local Definition forget_equiv (f : Circle <~> Circle) : Circle -> Circle := f.
  Local Definition rotation_component :
    component (equiv_idmap Circle) <~> component (idmap : Circle -> Circle).
  Proof.
    simple refine (equiv_adjointify
      (fun z => (forget_equiv z.1; Trunc_functor (-1) (ap forget_equiv) z.2)) _ _ _).
    - intros [f h].
      assert (hf : IsEquiv f).
      { refine (Trunc_rec _ h). intro p. exact (transport IsEquiv p^ (isequiv_idmap _)). }
      exists (Build_Equiv _ _ f hf).
      refine (Trunc_functor (-1) _ h). intro p. exact (path_equiv (e1:=Build_Equiv _ _ f hf) (e2:=equiv_idmap Circle) p).
    - intros [f h]. apply path_sigma_hprop. reflexivity.
    - intros [e h]. apply path_sigma_hprop. apply path_equiv. reflexivity.
  Defined.

  Definition positive_turn : forall x : Circle, x = x.
  Proof.
    simple refine (Circle_ind _ loop _).
    rewrite transport_paths_lr. rewrite concat_Vp, concat_1p. reflexivity.
  Defined.

  Local Definition components_of_section {A : Type} `{IsConnected 0 A} (a : A)
      (P : A -> Type) `{forall x, IsHSet (P x)} (s : forall x, P x) :
    component (@exist A P a (s a)) <~> A.
  Proof.
    simple refine (equiv_adjointify (fun z => z.1.1)
      (fun x => ((x;s x); Trunc_functor (-1) (ap (fun y => (y;s y)))
        (merely_path_is0connected A x a))) _ _).
    - intro x. reflexivity.
    - intros [[x u] h]. apply path_sigma_hprop.
      apply (ap (@exist A P x)).
      refine (Trunc_rec _ h). intro p.
      exact (transport (fun z : sig P => s z.1 = z.2) p^ 1).
  Defined.

  Local Definition change_component {A : Type} {a b : A} (p : a=b) :
    component a <~> component b :=
    equiv_transport (@component A) p.

  Local Definition circle_maps := (equiv_Circle_rec Circle)^-1%equiv.
  Local Definition turn_at_identity :
    circle_maps idmap = (base; positive_turn base).
  Proof. apply (ap (exist _ base)). apply ap_idmap. Defined.

  Definition evaluate_rotation : component (idmap : Circle -> Circle) <~> Circle :=
    components_of_section base (fun x => x=x) positive_turn
    oE change_component turn_at_identity oE component_equiv circle_maps idmap.

  Definition loop_equiv : loops BU <~> Circle :=
    evaluate_rotation oE rotation_component oE loops_automorphisms.

  Local Definition change_value {A : Type} {a b : A}
      (p : a=b) (z : component a) : (change_component p z).1 = z.1.
  Proof. destruct p. reflexivity. Defined.

  Definition evaluation_value (z : component (idmap : Circle -> Circle)) :
    evaluate_rotation z = z.1 base :=
    ap pr1 (change_value turn_at_identity (component_equiv circle_maps idmap z)).

  Definition loop_evaluation (p : loops BU) :
    loop_equiv p = transport idmap (ap (@pr1 _ orientation) p) base.
  Proof.
    refine (evaluation_value _ @ _). reflexivity.
  Defined.

  Definition pointed_loops : loops BU <~>* pCircle.
  Proof. snapply Build_pEquiv'; [exact loop_equiv | exact (loop_evaluation 1)]. Defined.

  Definition merely_oriented_path (z : BU) : merely (point BU = z).
  Proof.
    destruct z as [X u]. revert u. simple refine (Trunc_ind _ _).
    intros p. destruct p. exact (tr 1).
  Defined.

  Definition universal_evaluation (z : BU) (p : point BU = z) : z.1 :=
    transport (@pr1 _ orientation) p base.
  Definition evaluation_at_origin (p : loops BU) :
    universal_evaluation (point BU) p = loop_equiv p :=
    transport_compose idmap (@pr1 _ orientation) p base @ (loop_evaluation p)^.

  Definition universal_path_family (z : BU) : (point BU = z) <~> z.1.
  Proof.
    refine (Build_Equiv _ _ (universal_evaluation z) _).
    refine (Trunc_rec _ (merely_oriented_path z)). intro p. destruct p.
    exact (@isequiv_homotopic _ _ loop_equiv _ _ (fun q => (evaluation_at_origin q)^)).
  Defined.
  Definition universal_total_contractible : Contr {z : BU & z.1}.
  Proof.
    exact (istrunc_equiv_istrunc _ (equiv_functor_sigma_id universal_path_family)).
  Defined.

  Local Instance BU_connected : IsConnected (Tr 1) BU.
  Proof.
    refine (isconnected_isconnected_allpath 0 BU (mA:=tr (point BU)) _).
    intros x y.
    pose proof (merely_oriented_path x) as hx.
    pose proof (merely_oriented_path y) as hy.
    strip_truncations. destruct hx, hy.
    exact (isconnected_equiv' 0 Circle loop_equiv^-1 isconnected_Circle).
  Defined.

  Local Instance BU_truncated : IsTrunc 2 BU.
  Proof.
    apply istrunc_S. intros x y.
    pose proof (merely_oriented_path x) as hx.
    pose proof (merely_oriented_path y) as hy.
    strip_truncations. destruct hx, hy.
    exact (istrunc_equiv_istrunc Circle loop_equiv^-1).
  Defined.

  Definition circle_loops : psphere 1 <~>* loops BU :=
    pointed_loops^-1* o*E pequiv_S1_Circle.

  Definition oriented_classifying_equiv : pTr 2 (psphere 2) <~>* BU :=
    (pequiv_ptr (n:=2))^-1* o*E pequiv_ptr_psusp_loops BU O
      o*E emap (pTr 2 o psusp) (pointed_equiv_equiv circle_loops).

  Definition equatorial_classifier (z : Sphere 2) : BU :=
    oriented_classifying_equiv (tr z).

  Definition classifier_meridian (x : Sphere 1) :
    ap equatorial_classifier (merid x) = circle_loops x.
  Proof.
    change (ap (loop_susp_counit BU o functor_susp circle_loops) (merid x)
      = circle_loops x).
    refine (ap_compose (functor_susp circle_loops) (loop_susp_counit BU) (merid x)
      @ ap (ap (loop_susp_counit BU)) (functor_susp_beta_merid circle_loops x) @ _).
    exact (@Susp_rec_beta_merid _ _ (point BU) (point BU) idmap (circle_loops x)).
  Defined.

  Definition classifying_action_on_unit (x : Sphere 1) :
    transport (fun z => (equatorial_classifier z).1) (merid x) base = S1_to_Circle x.
  Proof.
    refine (transport_compose idmap (fun z => (equatorial_classifier z).1) _ _ @ _).
    refine (ap (fun p => transport idmap p base) (ap_compose _ _ _ @ ap (ap pr1) (classifier_meridian x)) @ _).
    refine ((loop_evaluation (circle_loops x))^ @ _).
    apply eisretr.
  Defined.
End Forms.
End OrientedCircleBU.
