{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesJoin where

-- Join coordinates natural in one variable. No orientation comparison
-- between the two choices of variable is required for nullity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.HITs.Sn using (S₊; IsoSucSphereSusp)
open import Cubical.HITs.Susp using (Susp; suspFun; north; south; merid; Susp-iso-joinBool)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.JoinMaps as JM
import SyntheticGeometry.BS3.Selected.JoinAssociatorNaturality as Assoc

Suspⁿ : ℕ → Type₀ → Type₀
Suspⁿ zero X = X
Suspⁿ (suc n) X = Susp (Suspⁿ n X)

up : (n : ℕ) {X Y : Type₀} → (X → Y) → Suspⁿ n X → Suspⁿ n Y
up zero f = f
up (suc n) f = suspFun (up n f)

private
  id : {X : Type₀} → X → X
  id x = x

  base : (X : Type₀) → J.join X Bool ≃ Susp X
  base X = isoToEquiv (invIso Susp-iso-joinBool)

  base-law : {X Y : Type₀} (f : X → Y) (z : J.join X Bool) →
    fst (base Y) (J.join→ f id z) ≡ suspFun f (fst (base X) z)
  base-law f (J.inl x) = refl
  base-law f (J.inr true) = refl
  base-law f (J.inr false) = refl
  base-law f (J.push x true i) = refl
  base-law f (J.push x false i) = refl

  split : (n : ℕ) → S₊ (suc n) ≃ J.join (S₊ n) Bool
  split n = compEquiv (isoToEquiv (IsoSucSphereSusp n)) (invEquiv (base (S₊ n)))

  head : (n : ℕ) (X : Type₀) → J.join X (S₊ (suc n)) ≃ J.join (J.join X (S₊ n)) Bool
  head n X = compEquiv (JM.map-equiv (idEquiv _) (split n)) (invEquiv J.joinAssocDirect)

  head-law : {X Y : Type₀} (n : ℕ) (f : X → Y) (z : J.join X (S₊ (suc n)))
    → fst (head n Y) (J.join→ f id z) ≡ J.join→ (J.join→ f id) id (fst (head n X) z)
  head-law n f z = cong (invEq J.joinAssocDirect)
    (JM.map-compose f id id (fst (split n)) z ∙ sym (JM.map-compose id (fst (split n)) f id z)
       ∙ JM.map-homotopy (λ _ → refl) (λ b → sym (JM.map-id b)) (J.join→ id (fst (split n)) z))
    ∙ Assoc.Maps.natural f id id (J.join→ id (fst (split n)) z)

  suspend-law : {X Y A B : Type₀} (f : X → Y) (g : A → B) (s : X → A) (t : Y → B)
    → ((x : X) → t (f x) ≡ g (s x))
    → (z : J.join X Bool) → fst (base B) (J.join→ t id (J.join→ f id z))
       ≡ suspFun g (fst (base A) (J.join→ s id z))
  suspend-law f g s t p z = cong (fst (base _))
    (JM.map-compose f id t id z ∙ JM.map-homotopy p (λ _ → refl) z
      ∙ sym (JM.map-compose s id g id z))
    ∙ base-law g (J.join→ s id z)

abstract
  chart : (n : ℕ) (X : Type₀) → J.join X (S₊ n) ≃ Suspⁿ (suc n) X
  chart zero X = base X
  chart (suc n) X = compEquiv (head n X)
    (compEquiv (JM.map-equiv (chart n X) (idEquiv _)) (base _))

  natural : (n : ℕ) {X Y : Type₀} (f : X → Y) (z : J.join X (S₊ n))
    → fst (chart n Y) (J.join→ f id z) ≡ up (suc n) f (fst (chart n X) z)
  natural zero f z = base-law f z
  natural (suc n) {X} {Y} f z =
    cong (fst (base _) ∘ J.join→ (fst (chart n Y)) id) (head-law n f z)
    ∙ suspend-law (J.join→ f id) (up (suc n) f)
       (fst (chart n X)) (fst (chart n Y)) (natural n f) (fst (head n X) z)

  left : (n : ℕ) (X : Type₀) → J.join (S₊ n) X ≃ Suspⁿ (suc n) X
  left n X = compEquiv (isoToEquiv J.join-comm) (chart n X)

  natural-left : (n : ℕ) {X Y : Type₀} (f : X → Y) (z : J.join (S₊ n) X)
    → fst (left n Y) (J.join→ id f z) ≡ up (suc n) f (fst (left n X) z)
  natural-left n {X} {Y} f z = cong (fst (chart n Y)) (swap z)
    ∙ natural n f (Iso.fun J.join-comm z)
    where
    swap : (v : J.join (S₊ n) X) → Iso.fun J.join-comm (J.join→ id f v)
      ≡ J.join→ f id (Iso.fun J.join-comm v)
    swap (J.inl a) = refl
    swap (J.inr b) = refl
    swap (J.push a b i) = refl
