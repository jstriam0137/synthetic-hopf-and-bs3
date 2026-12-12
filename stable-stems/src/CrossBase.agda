{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossBase where

-- Compare the original mixed square with the polarized mixed square
-- by interpolating its two correction paths. All eight outside clauses
-- of the join multiplication are fixed during this interpolation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Pointed using (Pointed; typ; _≃∙_; ua∙)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Join as J
open import Cubical.Homotopy.Loopspace using (Ω)
open import StemSeven.JamesThirdStem using (EtaOnto)
import SyntheticGeometry.BS3.LoopMultiplication as L
open import CrossLow using (Q∙; Q; o; δ)
import CrossLow
import CrossMixed

Seven = J.join Q Q
twice : Seven → Seven
twice = J.join→ δ δ

module On {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) where
  open CrossMixed.On P e public
  module M = At model

  private
    chart : {x y : Q} (h : x ≡ y) → (x ≡ y) ≃ (o ≡ o)
    chart {x} h = compEquiv (compPathrEquiv (sym h)) (pathToEquiv (sym (cong (λ Z → typ (Ω Z))
      (ua∙ {A = Q∙} {B = Q , x} (L.left-translation P Q∙ e x) (L.unit-right P Q∙ e x)))))

    oldCancel : (a c : Q) → M.Cancel a c
    oldCancel a c = Double.inverse-right (X a c)
    oldMove : (d b : Q) → M.Move d b
    oldMove d b = Double.negative-left d (Imag.conjugate b)

    C = (a c : Q) → M.cancel (δ a) (δ c) ≡ oldCancel (δ a) (δ c)
    N = (d b : Q) → M.move (δ d) (δ b) ≡ oldMove (δ d) (δ b)

    compare : C → N → (x y : Seven) →
      M.multiply (twice x) (twice y) ≡ Double.multiply (twice x) (twice y)
    compare h k (J.inl a) (J.inl c) = refl
    compare h k (J.inl a) (J.inr d) = refl
    compare h k (J.inr b) (J.inl c) = refl
    compare h k (J.inr b) (J.inr d) = refl
    compare h k (J.inl a) (J.push c d j) = refl
    compare h k (J.inr b) (J.push c d j) = refl
    compare h k (J.push a b i) (J.inl c) = refl
    compare h k (J.push a b i) (J.inr d) = refl
    compare h k (J.push a b i) (J.push c d j) z =
      M.AtFour.square (δ a) (δ b) (δ c) (δ d) (h a c z) (k d b z) i j

  abstract
    base : EtaOnto → T.∥ ((x y : Seven) →
      M.multiply (twice x) (twice y) ≡ Double.multiply (twice x) (twice y)) ∥₁
    base eta = T.rec T.squash₁ (λ h → T.map (compare h)
      (CrossLow.On.choose eta {A = M.Move} (λ d b → chart (M.move d b)) M.move oldMove))
      (CrossLow.On.choose eta {A = M.Cancel} (λ a c → chart (M.cancel a c)) M.cancel oldCancel)
