{-# OPTIONS --safe --cubical --guardedness #-}
module ConnectedChoice where

-- Descent along a connected type of choices. A map to a set has a
-- distinguished value. A proposition-valued specification picks out
-- a single element as soon as it does so in each fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T

module Descent {ℓ ℓ' : Level} {I : Type ℓ} {X : Type ℓ'}
  (inhabited : T.∥ I ∥₁)
  (connected : (s t : I) → T.∥ s ≡ t ∥₁)
  (set : isSet X) where

  private
    factor : (I → X) → T.∥ I ∥₁ → X
    factor f = T.rec→Set set f λ s t →
      T.rec (set (f s) (f t)) (cong f) (connected s t)

  abstract
    value : (I → X) → X
    value f = factor f inhabited

    computes : (f : I → X) (t : I) → value f ≡ f t
    computes f t = cong (factor f) (T.squash₁ inhabited T.∣ t ∣₁)

module Family {ℓ ℓ' : Level} {I : Type ℓ} {X : Type ℓ'}
  (inhabited : T.∥ I ∥₁)
  (connected : (s t : I) → T.∥ s ≡ t ∥₁)
  (set : isSet X) (P : I → X → Type ℓ')
  (prop : ∀ t x → isProp (P t x)) where

  Holds : X → Type (ℓ-max ℓ ℓ')
  Holds x = T.∥ Σ[ t ∈ I ] P t x ∥₁

  abstract
    on : (t : I) (x : X) → Holds x → P t x
    on t x = T.rec (prop t x) λ { (s , p) →
      T.rec (prop t x) (λ q → subst (λ u → P u x) q p) (connected s t) }

    unique : (∀ t x y → P t x → P t y → x ≡ y) →
      ∀ x y → Holds x → Holds y → x ≡ y
    unique u x y p q = T.rec (set _ _) (λ t → u t x y (on t x p) (on t y q)) inhabited

    select : (∀ t x y → P t x → P t y → x ≡ y) →
      T.∥ Σ[ x ∈ X ] Holds x ∥₁ → isContr (Σ[ x ∈ X ] Holds x)
    select u = T.rec isPropIsContr λ a → a , λ b → Σ≡Prop (λ _ → T.squash₁)
      (unique u (fst a) (fst b) (snd a) (snd b))
