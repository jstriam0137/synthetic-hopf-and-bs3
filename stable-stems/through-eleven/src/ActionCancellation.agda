{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ActionCancellation where

-- A rotation can be transferred to a spare copy of the same
-- sphere if interchange on the self-join is homotopic to identity.
-- All homotopies here depend on the automorphism, so they also
-- apply to families of automorphisms without choosing paths in Aut.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (Susp; suspFun; Susp-iso-joinBool)
open import Cubical.HITs.Join using (join; join→; join-commFun; joinAssocDirect; inl; inr; push)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import SyntheticGeometry.BS3.Polar.JoinMaps using (map-compose; map-homotopy; map-id; map-equiv)
import SyntheticGeometry.BS3.Selected.JoinAssociatorNaturality as Assoc
import StableStems.JoinSwap as Swap
open import TorsorDouble using (Q; module Octonions)
import HopfAction as H

private
  id : {A : Type₀} → A → A
  id = idfun _

  cancel : {A B : Type₀} (e : A ≃ B) {x y : A} → fst e x ≡ fst e y → x ≡ y
  cancel e {x} {y} p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

module Move (X : Type₀) (swap : (z : join X X) → join-commFun z ≡ z) (r : X → X) where
  private
    natural : (z : join X X) → join-commFun (join→ id r z) ≡ join→ r id (join-commFun z)
    natural (inl x) = refl
    natural (inr y) = refl
    natural (push x y i) = refl

  abstract
    transfer : (z : join X X) → join→ id r z ≡ join→ r id z
    transfer z = sym (swap _) ∙ natural z ∙ cong (join→ r id) (swap z)

    diagonal : (z : join X X) → join→ r r z ≡ join→ (r ∘ r) id z
    diagonal z = sym (map-compose id r r id z) ∙ cong (join→ r id) (transfer z)
      ∙ map-compose r id r id z

    nested : {C : Type₀} (z : join X (join X C)) →
      join→ id (join→ r id) z ≡ join→ r id z
    nested {C} z = cancel (invEquiv (joinAssocDirect {A = X} {B = X} {C = C}))
      {join→ id (join→ r id) z} {join→ r (join→ id id) z}
      (Assoc.Maps.natural id r id z ∙ map-homotopy transfer (λ _ → refl) (Assoc.Maps.back id r id z)
        ∙ sym (Assoc.Maps.natural r id id z))
      ∙ map-homotopy (λ _ → refl) map-id z

  private
    b : join X Bool ≃ Susp X
    b = isoToEquiv (invIso Susp-iso-joinBool)
    u = map-equiv (idEquiv X) b
    square : (z : join X Bool) → fst b (join→ r id z) ≡ suspFun r (fst b z)
    square (inl x) = refl
    square (inr true) = refl
    square (inr false) = refl
    square (push x true i) = refl
    square (push x false i) = refl

  abstract
    suspended : (z : join X (Susp X)) → join→ id (suspFun r) z ≡ join→ r id z
    suspended z = sym (cong (join→ id (suspFun r)) (secEq u z))
      ∙ map-compose id (fst b) id (suspFun r) w
      ∙ map-homotopy (λ _ → refl) (λ t → sym (square t)) w
      ∙ sym (map-compose id (join→ r id) id (fst b) w)
      ∙ cong (fst u) (nested w) ∙ map-compose r id id (fst b) w
      ∙ sym (map-compose id (fst b) r id w) ∙ cong (join→ r id) (secEq u z)
      where
      w : join X (join X Bool)
      w = invEq u z

-- Equivariance identifies a single rotation on the target with
-- two on the source. After adjoining X, one rotation cancels.
module Cancel (X : Type₀) (swap : (z : join X X) → join-commFun z ≡ z)
  (p : join X X → Susp X) (r : X → X) (invertible : isEquiv r)
  (equivariant : (z : join X X) → p (join→ r r z) ≡ suspFun r (p z)) where
  private
    module R = Move X swap r
    a = join→ r (idfun X)
    v = map-equiv (r , invertible) (idEquiv (Susp X))
    abstract
      move : (z : join X (join X X)) → join→ id (p ∘ a) z ≡ join→ r p z
      move z = sym (map-compose id a id p z) ∙ cong (join→ id p) (R.nested z)
        ∙ map-compose r id id p z

      twice : (z : join X (join X X)) → join→ r (p ∘ a) z ≡ join→ r p z
      twice z = sym (map-compose r id id (p ∘ a) z) ∙ sym (cong (join→ id (p ∘ a)) (R.nested z))
        ∙ map-compose id a id (p ∘ a) z
        ∙ map-homotopy (λ _ → refl) (λ w → cong p (map-compose r id r id w ∙ sym (R.diagonal w))
          ∙ equivariant w) z
        ∙ sym (map-compose id p id (suspFun r) z)
        ∙ R.suspended (join→ id p z) ∙ map-compose id p r id z

  abstract
    constant : (z : join X (join X X)) → join→ id (p ∘ a) z ≡ join→ id p z
    constant z = cancel v {join→ id (p ∘ a) z} {join→ id p z}
      (map-compose id (p ∘ a) r id z ∙ twice z ∙ sym (map-compose id p r id z))

    external : (z : join X (join X X)) → join→ r p z ≡ join→ id p z
    external z = sym (move z) ∙ constant z

import SyntheticGeometry.BS3.JoinDiamond as Diamond
private
  agree : {X : Type₀} (r : X → X) (w : join X X) → join→ r r w ≡ Diamond.Image.map r r w
  agree r (inl x) = refl
  agree r (inr y) = refl
  agree r (push x y i) = refl

abstract
  swap-seven : (z : join (S₊ 7) (S₊ 7)) → join-commFun z ≡ z
  swap-seven z = cancel (isoToEquiv (IsoSphereJoin 7 7)) {join-commFun z} {z}
    (Swap.Orientation.Odd.swap 5 24 refl z)

module Rotations (X : Type₀) (swap : (z : join X X) → join-commFun z ≡ z)
  (p : join X X → Susp X) (r : Q → X → X) (unit : (x : X) → r (ptSn 3) x ≡ x)
  (eq : (t : Q) (w : join X X) → p (Diamond.Image.map (r t) (r t) w) ≡ suspFun (r t) (p w)) where

  single : Q → join X X → Susp X
  single t = p ∘ join→ (r t) id

  private
    abstract
      equiv : (t : Q) → isEquiv (r t)
      equiv t = Tr.rec (isPropIsEquiv _)
        (λ q → subst (λ u → isEquiv (r u)) q
          (subst isEquiv (sym (funExt unit)) (idIsEquiv X)))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 2 (sphereConnected 3)) (ptSn 3) t))

  module At (t : Q) = Cancel X swap p (r t) (equiv t)
    (λ w → cong p (agree (r t) w) ∙ eq t w)

  abstract
    constant : (t : Q) (z : join X (join X X)) → join→ id (single t) z ≡ join→ id p z
    constant t = At.constant t

    twice : (m : Q → Q → Q) → ((t : Q) (x : X) → r (m t t) x ≡ r t (r t x)) →
      (t : Q) (z : join X X) → single (m t t) z ≡ suspFun (r t) (p z)
    twice m law t z = cong p (map-homotopy (law t) (λ _ → refl) z
      ∙ sym (Move.diagonal X swap (r t) z) ∙ agree (r t) z) ∙ eq t z

module Seven = Rotations (S₊ 7) swap-seven H.Seven.H.p Octonions.rotate
  Octonions.rotate-unit H.Seven.Action.equivariant

import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as M
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
module D = M.Construction Polar.agreement

private
  abstract
    conjugate-square : {ℓ : Level} {X : Type ℓ} {Y : Type₀} (e : X ≃ Y) (f g : X → X) →
      ((x : X) → g x ≡ f (f x)) → (y : Y) →
      fst e (g (invEq e y)) ≡ fst e (f (invEq e (fst e (f (invEq e y)))))
    conjugate-square e f g h y = cong (fst e) (h (invEq e y)
      ∙ cong f (sym (retEq e (f (invEq e y)))))

abstract
  rotate-square : (t : Q) (x : S₊ 7) →
    Octonions.rotate (D.multiply t t) x ≡ Octonions.rotate t (Octonions.rotate t x)
  rotate-square t = conjugate-square (fst Octonions.coordinates)
    (Octonions.β t) (Octonions.β (D.multiply t t)) (Octonions.action t t)
