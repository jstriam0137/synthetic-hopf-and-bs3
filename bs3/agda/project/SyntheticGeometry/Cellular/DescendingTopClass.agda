{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.DescendingTopClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.TopKernelArithmetic as TK
import SyntheticGeometry.Cellular.LowerOrbit.MatchingCocycles as MC

private
  variable ℓJ ℓA ℓB ℓT ℓZ : Level

module Descent {J : Type ℓJ} {A : Type ℓA} {B : Type ℓB} {T : Type ℓT}
  (l : J → A) (r : J → B) (u : A → T) (v : B → T)
  (c : (j : J) → u (l j) ≡ v (r j)) (Z : Pointed ℓZ) where
  module K = TK.Arithmetic (Ω Z)
  open K using (Weight; times)
  module Matching = MC.Matching l r u v c Z
  module Classes (eJ : Weight → J → typ (Ω Z)) (eA : Weight → A → typ (Ω Z))
    (eB : Weight → B → typ (Ω Z)) (eT : Weight → T → typ (Ω Z))
    (genA : (f : A → typ (Ω Z)) → PT.∥ Σ[ w ∈ Weight ] f ≡ eA w ∥₁)
    (genB : (f : B → typ (Ω Z)) → PT.∥ Σ[ w ∈ Weight ] f ≡ eB w ∥₁)
    (inj : (a b : Weight) → eJ a ≡ eJ b → PT.∥ a ≡ b ∥₁)
    (a4 : (w : Weight) → PT.∥ (λ j → eA w (l j)) ≡ eJ (times 4 w) ∥₁)
    (b3 : (w : Weight) → PT.∥ (λ j → eB w (r j)) ≡ eJ (times 3 w) ∥₁)
    (ta3 : (w : Weight) → PT.∥ (λ x → eT w (u x)) ≡ eA (times 3 w) ∥₁)
    (tb4 : (w : Weight) → PT.∥ (λ x → eT w (v x)) ≡ eB (times 4 w) ∥₁) where
    legs : (k : P.Pushout l r → typ (Ω Z)) → PT.∥ Σ[ w ∈ Weight ]
      (((x : A) → k (P.inl x) ≡ eT w (u x)) × ((y : B) → k (P.inr y) ≡ eT w (v y))) ∥₁
    legs k = PT.rec PT.squash₁
      (λ { (a , ha) → PT.rec PT.squash₁ (λ { (b , hb) →
        PT.rec PT.squash₁ (λ sa → PT.rec PT.squash₁ (λ sb →
          PT.rec PT.squash₁ (finish a b ha hb)
            (inj (times 4 a) (times 3 b) (funExt λ j → sym (funExt⁻ sa j)
              ∙ sym (funExt⁻ ha (l j)) ∙ cong k (P.push j)
              ∙ funExt⁻ hb (r j) ∙ funExt⁻ sb j))) (b3 b)) (a4 a) })
        (genB (λ y → k (P.inr y))) }) (genA (λ x → k (P.inl x)))
      where
      finish : (a b : Weight) → (λ x → k (P.inl x)) ≡ eA a → (λ y → k (P.inr y)) ≡ eB b
        → times 4 a ≡ times 3 b → PT.∥ Σ[ w ∈ Weight ]
          (((x : A) → k (P.inl x) ≡ eT w (u x)) × ((y : B) → k (P.inr y) ≡ eT w (v y))) ∥₁
      finish a b ha hb eq = PT.rec PT.squash₁
        (λ av → PT.map (λ bv → w ,
          (λ x → funExt⁻ ha x ∙ cong (λ z → eA z x) (sym (fst solution)) ∙ sym (funExt⁻ av x)) ,
          (λ y → funExt⁻ hb y ∙ cong (λ z → eB z y) (sym (snd solution)) ∙ sym (funExt⁻ bv y))) (tb4 w))
        (ta3 w)
        where
        w = fst (K.kernel a b eq)
        solution = snd (K.kernel a b eq)
    extend : ((t : J → typ (Ω (Ω Z)))
      → PT.∥ Σ[ h ∈ (B → typ (Ω (Ω Z))) ] ((j : J) → h (r j) ≡ t j) ∥₁)
      → (k : P.Pushout l r → typ (Ω Z))
      → PT.∥ Σ[ f ∈ (T → typ (Ω Z)) ] k ≡ (λ x → f (Matching.projection x)) ∥₁
    extend extension k = PT.rec PT.squash₁
      (λ { (w , a , b) → PT.map (eT w ,_) (Matching.comparison k (eT w) a b extension) }) (legs k)
