From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import ClassifyingSpace EMSpace WhiteheadsPrinciple Suspension.
From HoTT.Spaces Require Import Circle Int Spheres.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.WildCat Require Import Core Equiv Universe.
Require OrientedCircleBU.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Module OrientedCircleEM.
Module U := OrientedCircleBU.OrientedCircleBU.

Section Comparison.
  Context `{Univalence}.

  Definition integer_circle : pClassifyingSpace abgroup_Z ->* pCircle.
  Proof.
    snapply pClassifyingSpace_rec.
    - apply istrunc_Circle.
    - exact (loopexp loop).
    - apply loopexp_add.
  Defined.

  Definition integer_circle_loop (n : Int) :
    fmap loops integer_circle (@bloop abgroup_Z n) = loopexp loop n.
  Proof.
    change (1 @ (ap integer_circle (@bloop abgroup_Z n) @ 1) = loopexp loop n).
    refine (concat_1p _ @ concat_p1 _ @ _).
    apply ClassifyingSpace_rec_beta_bloop.
  Defined.
  Definition integer_circle_positive :
    fmap loops integer_circle (bloop (1%int : abgroup_Z)) = loop.
  Proof. refine (integer_circle_loop 1%int @ _). apply concat_1p. Defined.

  Definition integer_circle_equiv : pClassifyingSpace abgroup_Z <~>* pCircle.
  Proof.
    snapply (Build_pEquiv integer_circle).
    apply isequiv_is0connected_isequiv_loops.
    snapply (cancelR_isequiv (@bloop abgroup_Z)).
    1: exact _.
    refine (@isequiv_homotopic _ _ (equiv_loopCircle_int^-1) _ _ _).
    intro n. exact (integer_circle_loop n)^.
  Defined.

  Definition degree_one_circle : pClassifyingSpace abgroup_Z <~>* psphere 1 :=
    pequiv_S1_Circle^-1* o*E integer_circle_equiv.

  Definition integer_K2_to_BU : K(abgroup_Z, 2) <~>* U.BU :=
    U.oriented_classifying_equiv
    o*E emap (pTr 2 o psusp) (pointed_equiv_equiv degree_one_circle).

  Definition BU_to_integer_K2 : U.BU <~>* K(abgroup_Z, 2) :=
    integer_K2_to_BU^-1*.

  (** Read the tautological bundle through the composite comparison,
      directly on the suspension presentation of the library K(Z,2). *)
  Definition integer_classifier (z : Susp (pClassifyingSpace abgroup_Z)) :=
    integer_K2_to_BU (tr z).
  Definition integer_clutch (b : pClassifyingSpace abgroup_Z) : Circle :=
    transport (fun z => (integer_classifier z).1) (merid b) base.

  Definition integer_clutch_value (b : pClassifyingSpace abgroup_Z) :
    integer_clutch b = S1_to_Circle (degree_one_circle b).
  Proof.
    refine (transport_compose (fun z => (U.equatorial_classifier z).1)
      (functor_susp degree_one_circle) (merid b) base @ _).
    refine (ap (fun p : @North (Sphere 1) = South =>
      transport (fun z => (U.equatorial_classifier z).1) p base)
      (functor_susp_beta_merid degree_one_circle b) @ _).
    exact (U.classifying_action_on_unit (degree_one_circle b)).
  Defined.

  Local Definition change_base {X Y : Type} {f g : X -> Y} (h : f == g)
      {x y : X} (p : x=y) : (h x)^ @ ap f p @ h y = ap g p.
  Proof. destruct p. exact (whiskerR (concat_p1 _) _ @ concat_Vp _). Defined.

  Definition integer_clutch_winding (n : Int) :
    Circle_encode base ((integer_clutch_value (@bbase abgroup_Z))^
      @ ap integer_clutch (@bloop abgroup_Z n) @ integer_clutch_value (@bbase abgroup_Z)) = n.
  Proof.
    refine (ap (Circle_encode base) (change_base integer_clutch_value (@bloop abgroup_Z n)) @ _).
    refine (ap (Circle_encode base) _ @ Circle_encode_loopexp n).
    change (ap (S1_to_Circle o Circle_to_S1 o integer_circle) (@bloop abgroup_Z n)
      = loopexp loop n).
    refine (ap_compose integer_circle (S1_to_Circle o Circle_to_S1) _ @ _).
    rewrite ClassifyingSpace_rec_beta_bloop.
    rewrite ap_loopexp. apply (ap (fun p => loopexp p n)).
    refine (ap_compose Circle_to_S1 S1_to_Circle loop @ _).
    unfold Circle_to_S1. rewrite Circle_rec_beta_loop.
    unfold S1_to_Circle. rewrite ap_pp, ap_V, !Susp_rec_beta_merid. apply concat_p1.
  Defined.
End Comparison.
End OrientedCircleEM.
