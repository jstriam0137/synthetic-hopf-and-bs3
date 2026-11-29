{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.PrimitiveRestrictions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.TopKernelArithmetic as TK

private
  variable ℓT ℓA ℓB ℓX : Level

module Joint {T : Type ℓT} {A : Type ℓA} {B : Type ℓB}
  (u : A → T) (v : B → T) (X : Pointed ℓX) where
  module K = TK.Arithmetic X
  open K using (Weight; zero-weight; plus; times)
  module Classes (t : Weight → T → typ X) (a : Weight → A → typ X) (b : Weight → B → typ X)
    (gen : (g : T → typ X) → PT.∥ Σ[ w ∈ Weight ] g ≡ t w ∥₁)
    (ia : (x y : Weight) → a x ≡ a y → PT.∥ x ≡ y ∥₁)
    (ib : (x y : Weight) → b x ≡ b y → PT.∥ x ≡ y ∥₁)
    (t0 : t zero-weight ≡ (λ _ → pt X))
    (a0 : a zero-weight ≡ (λ _ → pt X)) (b0 : b zero-weight ≡ (λ _ → pt X))
    (da : (w : Weight) → PT.∥ (λ x → t w (u x)) ≡ a (times 3 w) ∥₁)
    (db : (w : Weight) → PT.∥ (λ x → t w (v x)) ≡ b (times 4 w) ∥₁) where
    joint : (g : T → typ X) → (λ x → g (u x)) ≡ (λ _ → pt X)
      → (λ x → g (v x)) ≡ (λ _ → pt X) → PT.∥ g ≡ (λ _ → pt X) ∥₁
    joint g left right = PT.rec PT.squash₁
      (λ { (w , h) → PT.rec PT.squash₁ (λ la → PT.rec PT.squash₁ (λ lb →
        PT.rec PT.squash₁ (λ ma → PT.map (λ mb → h
          ∙ cong t (sym (K.W.unitr w) ∙ cong (plus w) (sym ma) ∙ mb) ∙ t0)
          (ib (times 4 w) zero-weight (sym lb ∙ cong (λ f x → f (v x)) (sym h) ∙ right ∙ sym b0)))
        (ia (times 3 w) zero-weight (sym la ∙ cong (λ f x → f (u x)) (sym h) ∙ left ∙ sym a0)))
        (db w)) (da w) }) (gen g)
