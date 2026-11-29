(** Normalize a raw multiplication uniformly, including the disconnected
    real case. Pole exchange uses an equivalence, never North = South.
    The raw multiplication and translation equivalences remain explicit
    inputs: this file is a consumer, not the missing finite carrier maker. *)
From HoTT Require Import Basics Types Pointed Homotopy.Suspension
  Homotopy.HSpace.Core Spaces.Spheres.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** Reused from the checked C normalization. *)
Definition normalize_unit_translations (X : pType) (m : X -> X -> X)
  (L := m (point X)) (R := fun x => m x (point X))
  `{IsEquiv X X L} `{IsEquiv X X R} : IsHSpace X.
Proof.
  snapply Build_IsHSpace.
  - exact (fun x y => L^-1 (m (R^-1 (L x)) y)).
  - intro y. refine (ap (fun t => L^-1 (m t y)) (eissect R (point X)) @ _).
    exact (eissect L y).
  - intro x. refine (ap L^-1 (eisretr R (L x)) @ _).
    exact (eissect L x).
Defined.

Section AllTranslations.
  Context (X : pType) (m : X -> X -> X)
    (left : forall x, IsEquiv (m x))
    (right : forall y, IsEquiv (fun x => m x y)).
  Local Existing Instance left.
  Local Existing Instance right.
  Definition normalized_hspace : IsHSpace X := normalize_unit_translations X m.
  Definition normalized_left_translation x : IsEquiv (@hspace_op X normalized_hspace x).
  Proof. unfold normalized_hspace, normalize_unit_translations. cbn. typeclasses eauto. Defined.
  Definition normalized_right_translation y : IsEquiv (fun x => @hspace_op X normalized_hspace x y).
  Proof.
    exact (equiv_isequiv
      ((Build_Equiv _ _ (m (point X)) (left (point X)))^-1 oE
       Build_Equiv _ _ (fun x => m x y) (right y) oE
       (Build_Equiv _ _ (fun x => m x (point X)) (right (point X)))^-1 oE
       Build_Equiv _ _ (m (point X)) (left (point X)))).
  Defined.
End AllTranslations.

Definition north_to_south_equiv (n : nat) : psphere n <~>* [Sphere n, South].
Proof.
  destruct n as [|n]; exact (Build_pEquiv' (equiv_susp_neg _) idpath).
Defined.

Section Transfer.
  Context {A B : pType} (e : A <~>* B) (M : IsHSpace B)
    (left : forall b, IsEquiv (@hspace_op B M b))
    (right : forall b, IsEquiv (fun x => @hspace_op B M x b)).
  Local Existing Instance M.
  Local Existing Instance left.
  Local Existing Instance right.
  Definition transfer_hspace : IsHSpace A := ishspace_equiv_hspace e.
  Definition transfer_left_translation a : IsEquiv (@hspace_op A transfer_hspace a).
  Proof. unfold transfer_hspace, ishspace_equiv_hspace. cbn. typeclasses eauto. Defined.
  Definition transfer_right_translation a : IsEquiv (fun x => @hspace_op A transfer_hspace x a).
  Proof.
    exact (equiv_isequiv ((pointed_equiv_equiv e)^-1 oE
      Build_Equiv _ _ (fun x => @hspace_op B M x (e a)) (right (e a)) oE
      pointed_equiv_equiv e)).
  Defined.
End Transfer.

Definition spherical_normalized_hspace (n : nat) (m : Sphere n -> Sphere n -> Sphere n)
  (left : forall x, IsEquiv (m x)) (right : forall y, IsEquiv (fun x => m x y))
  : IsHSpace (psphere n) :=
  transfer_hspace (north_to_south_equiv n)
    (normalized_hspace [Sphere n, South] m left right).

Definition spherical_normalized_left (n : nat) (m : Sphere n -> Sphere n -> Sphere n)
  (left : forall x, IsEquiv (m x)) (right : forall y, IsEquiv (fun x => m x y)) (x : Sphere n)
  : IsEquiv (@hspace_op (psphere n) (spherical_normalized_hspace n m left right) x) :=
  transfer_left_translation (north_to_south_equiv n)
    (normalized_hspace [Sphere n, South] m left right)
    (normalized_left_translation [Sphere n, South] m left right) x.

Definition spherical_normalized_right (n : nat) (m : Sphere n -> Sphere n -> Sphere n)
  (left : forall x, IsEquiv (m x)) (right : forall y, IsEquiv (fun x => m x y)) (y : Sphere n)
  : IsEquiv (fun x => @hspace_op (psphere n) (spherical_normalized_hspace n m left right) x y) :=
  transfer_right_translation (north_to_south_equiv n)
    (normalized_hspace [Sphere n, South] m left right)
    (normalized_right_translation [Sphere n, South] m left right) y.


