{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleHopfDeviation where

-- Take the Hopf deviation in two variables. The two orders differ by
-- the Whitehead commutator on the cross terms of the square.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
open import DeviationInterchange
import ReducedCupFactors
import SphereOverlap

module On (n : ℕ) where
  d = suc (suc n)
  A = S₊ d
  o = ptSn d
  B = S₊ (d + d)
  C = S₊ ((d + d) + (d + d))

  module With (μ : A → A → A) (unit-l : (a : A) → μ o a ≡ a) (unit-r : (a : A) → μ a o ≡ a)
              {X : Type₀} (x : X) where
    private
      L = x ≡ x
      module R = ReducedCupFactors.For x
      commute = SphereOverlap.For.commute x (S₊∙ (suc n))

    module One (f : A → A → L) (left : (a : A) → f o a ≡ refl) (right : (a : A) → f a o ≡ refl) where
      D : A → A → A → L
      D a b c = δ (f a c) (f b c) (f (μ a b) c)

      F : A → A → A → A → L
      F a b c e = δ (D a b c) (D a b e) (D a b (μ c e))

      abstract
        D₁ : (b c : A) → D o b c ≡ refl
        D₁ b c = δ-L (left c) (cong (λ z → f z c) (unit-l b))
        D₂ : (a c : A) → D a o c ≡ refl
        D₂ a c = δ-R (left c) (cong (λ z → f z c) (unit-r a))
        D₃ : (a b : A) → D a b o ≡ refl
        D₃ a b = δ-unit (right a) (right b) (right (μ a b))

        F₁ : (b c e : A) → F o b c e ≡ refl
        F₁ b c e = δ-unit (D₁ b c) (D₁ b e) (D₁ b (μ c e))
        F₂ : (a c e : A) → F a o c e ≡ refl
        F₂ a c e = δ-unit (D₂ a c) (D₂ a e) (D₂ a (μ c e))
        F₃ : (a b e : A) → F a b o e ≡ refl
        F₃ a b e = δ-L (D₃ a b) (cong (D a b) (unit-l e))
        F₄ : (a b c : A) → F a b c o ≡ refl
        F₄ a b c = δ-R (D₃ a b) (cong (D a b) (unit-r c))

        factors : Σ[ k ∈ (C → L) ] ((a b c e : A) → k ((a ⌣S b) ⌣S (c ⌣S e)) ≡ F a b c e)
        factors = R.Four.descend d F F₁ F₂ F₃ F₄

        cross : Σ[ k ∈ (C → L) ] ((a b c e : A) → k ((a ⌣S e) ⌣S (b ⌣S c)) ≡ F a b c e)
        cross = reroute (R.Four.descend d (λ a e b c → F a b c e)
          (λ e b c → F₁ b c e) F₄ (λ a e c → F₂ a c e) (λ a e b → F₃ a b e))
          where
          reroute : Σ[ k ∈ (C → L) ] ((a e b c : A) → k ((a ⌣S e) ⌣S (b ⌣S c)) ≡ F a b c e) →
                    Σ[ k ∈ (C → L) ] ((a b c e : A) → k ((a ⌣S e) ⌣S (b ⌣S c)) ≡ F a b c e)
          reroute (k , p) = k , λ a b c e → p a e b c

    module Both (f : A → A → L) (left : (a : A) → f o a ≡ refl) (right : (a : A) → f a o ≡ refl) where
      open One f left right public
      module Rev = One (λ a b → f b a) right left

      abstract
        transpose : ((a b : A) → f b a ≡ sym (f a b)) →
          (a b c e : A) → Rev.F a b c e ≡ sym (F a b c e)
        transpose flip a b c e =
          cong₃ δ (step c) (step e) (step (μ c e))
          ∙ reverse (D a b c) (D a b e) (D a b (μ c e)) (common c) (common e)
            (commute (λ z → D z b c) (λ z → D z b e) (D₁ b c) (D₁ b e) a)
          where
          step : (t : A) → Rev.D a b t ≡ sym (D a b t)
          step t = cong₃ δ (flip a t) (flip b t) (flip (μ a b) t)
            ∙ reverse (f a t) (f b t) (f (μ a b) t)
              (commute (f a) (λ z → sym (f (μ a b) z)) (right a) (cong sym (right (μ a b))) t)
              (commute (f b) (λ z → sym (f (μ a b) z)) (right b) (cong sym (right (μ a b))) t)
              (commute (f a) (f b) (right a) (right b) t)
          common : (t : A) → D a b t ∙ sym (D a b (μ c e)) ≡ sym (D a b (μ c e)) ∙ D a b t
          common t = commute (λ z → D z b t) (λ z → sym (D z b (μ c e)))
            (D₁ b t) (cong sym (D₁ b (μ c e))) a

        cross-term : (a b c e : A) →
          f a e ∙ (F a b c e ∙ sym (Rev.F c e a b)) ∙ f b c ≡ f b c ∙ f a e
        cross-term a b c e = discrepancy (f a e) (f b c) (F a b c e) (Rev.F c e a b)
          (interchange (f a c) (f a e) (f b c) (f b e)
             (f a (μ c e)) (f b (μ c e)) (f (μ a b) c) (f (μ a b) e) (f (μ a b) (μ c e))
             (commute (λ z → f z e) (λ z → D z b c) (left e) (D₁ b c) a)
             (commute (λ z → D a z e) (λ z → f z c) (D₂ a e) (left c) b)
             (commute (f b) (λ z → Rev.D z e a) (right b) (Rev.D₁ e a) c)
             (commute (λ z → Rev.D c z b) (f a) (Rev.D₂ c b) (right a) e)
             (commute (Rev.D c e) (λ z → D z b c) (Rev.D₃ c e) (D₁ b c) a)
             (commute (λ z → D a z e) (Rev.D c e) (D₂ a e) (Rev.D₃ c e) b))
          (commute (λ z → Rev.F c e z b) (λ z → f z e) (Rev.F₃ c e b) (left e) a)
          (commute (Rev.F c e a) (λ z → f z c) (Rev.F₄ c e a) (left c) b)
