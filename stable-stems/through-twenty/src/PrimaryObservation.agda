{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimaryObservation where

-- An observation with bounded 2-power exponent descends across
-- any homomorphism whose kernel has surjective doubling.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import DivisibleKernel using (Divides; module Compare)
open import DyadicPowers using (dyadic; natural)

module Along {X K : Group₀} (p : GroupHom X K) (divides : Divides p) where
  abstract
    divide : (r : ℕ) (x : fst X) → isInKer p x →
      T.∥ Σ[ y ∈ fst X ] isInKer p y × (dyadic X r y ≡ x) ∥₁
    divide zero x h = T.∣ x , h , refl ∣₁
    divide (suc r) x h = T.rec T.squash₁ (λ { (v , z , e) →
      T.map (λ { (y , a , b) → y , a , cong (dyadic X 1) b ∙ e }) (divide r v z) })
      (divides x h)

  module Observe {Y : Group₀} (f : GroupHom X Y) (r : ℕ)
    (period : (v : fst X) → dyadic Y r (fst f v) ≡ GroupStr.1g (snd Y)) where
    abstract
      vanishes : (x : fst X) → isInKer p x → isInKer f x
      vanishes x h = T.rec (GroupStr.is-set (snd Y) _ _) (λ { (y , _ , e) →
        cong (fst f) (sym e) ∙ natural f r y ∙ period y }) (divide r x h)

      equal : (x y : fst X) → fst p x ≡ fst p y → fst f x ≡ fst f y
      equal = Compare.equal p f vanishes

      factor : (s : GroupHom K X) → ((y : fst K) → fst p (fst s y) ≡ y) →
        (x : fst X) → fst f (fst s (fst p x)) ≡ fst f x
      factor s sec x = equal _ x (sec (fst p x))
