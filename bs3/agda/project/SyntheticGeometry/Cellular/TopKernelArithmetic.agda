{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.TopKernelArithmetic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.WeightFold as WF

module Arithmetic {ℓ : Level} (X : Pointed ℓ) where
  module W = WF.Sum X
  open W using (Weight; plus; inverse; zero-weight) public
  times : ℕ → Weight → Weight
  times n a = W.fold n (λ _ → a)
  times-plus : (n : ℕ) (a b : Weight) → times n (plus a b) ≡ plus (times n a) (times n b)
  times-plus n a b = W.split n (λ _ → a) (λ _ → b)
  inverse-plus : (a b : Weight) → inverse (plus a b) ≡ plus (inverse a) (inverse b)
  inverse-plus a b = funExt λ q → W.orient-plus false (a q) (b q)
  times-inverse : (n : ℕ) (a : Weight) → times n (inverse a) ≡ inverse (times n a)
  times-inverse zero a = refl
  times-inverse (suc n) a = cong (plus (inverse a)) (times-inverse n a)
    ∙ sym (inverse-plus a (times n a))
  subtract : (a b : Weight) → plus (plus a b) (inverse b) ≡ a
  subtract a b = sym (W.associate a b (inverse b))
    ∙ cong (plus a) (W.invr b) ∙ W.unitr a
  kernel : (a b : Weight) → times 4 a ≡ times 3 b
    → Σ[ u ∈ Weight ] ((times 3 u ≡ a) × (times 4 u ≡ b))
  kernel a b h = plus b (inverse a) ,
    (times-plus 3 b (inverse a) ∙ cong (plus (times 3 b)) (times-inverse 3 a)
      ∙ cong (λ z → plus z (inverse (times 3 a))) (sym h) ∙ subtract a (times 3 a)) ,
    (times-plus 4 b (inverse a) ∙ cong (plus (times 4 b)) (times-inverse 4 a)
      ∙ cong (λ z → plus (times 4 b) (inverse z)) h ∙ subtract b (times 3 b))
