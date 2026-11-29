{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.EquivalenceMonodromy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma

module _ {ℓA ℓB : Level} {A : Type ℓA} {B : Type ℓB}
  (e : A ≃ A) (f : B ≃ B) (k : A ≃ B)
  (commutes : (x : A) → fst f (fst k x) ≡ fst k (fst e x)) where

  function-path : PathP (λ i → ua e i → ua f i) (fst k) (fst k)
  function-path = ua→ (λ x → ua-gluePath f (commutes x))

  abstract
    equivalence-path : PathP (λ i → ua e i ≃ ua f i) k k
    equivalence-path i = function-path i ,
      isProp→PathP (λ j → isPropIsEquiv (function-path j)) (snd k) (snd k) i

labelled-family-contractible : {ℓA ℓB : Level} (A : Type ℓA) (B : Type ℓB)
  → isContr (Σ[ L ∈ (A → Type ℓB) ] ((j : A) → L j ≃ B))
fst (labelled-family-contractible A B) = (λ _ → B) , (λ _ → idEquiv B)
snd (labelled-family-contractible A B) (L , k) i =
  (λ j → fst (contrSinglEquiv (k j) i)) , (λ j → snd (contrSinglEquiv (k j) i))
