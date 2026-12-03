{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayMonomialWeight where

-- Binary weights on the actual free commutative monoid of polynomial
-- variables. A finite list specifies which multiplicities to sum; no
-- claim that this list is exhaustive is needed for these inequalities.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-reflexive; ≤-trans; ≤-+-≤; ≤-·ˡ)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.MayBinaryWeight as Binary
import HopfInvariantOne.Algebra.CubicFrobenius as CF

sum-interchange : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
sum-interchange a b c d = sym (Nat.+-assoc a b (c + d))
  ∙ cong (a +_) (Nat.+-assoc b c d)
  ∙ cong (λ z → a + (z + d)) (Nat.+-comm b c)
  ∙ cong (a +_) (sym (Nat.+-assoc c b d))
  ∙ Nat.+-assoc a c (b + d)

module Construction (I : Type₀) (discreteI : Discrete I) (cost : I → ℕ) where
  Monomial = FCM.FreeComMonoid I

  indicator : I → I → ℕ
  indicator v w with discreteI v w
  ... | yes _ = 1
  ... | no _ = 0

  indicator-self : (v : I) → indicator v v ≡ 1
  indicator-self v with discreteI v v
  ... | yes _ = refl
  ... | no different = Empty.rec (different refl)

  indicator-other : (v w : I) → ¬ (v ≡ w) → indicator v w ≡ 0
  indicator-other v w different with discreteI v w
  ... | yes equal = Empty.rec (different equal)
  ... | no _ = refl

  multiplicity : I → Monomial → ℕ
  multiplicity v = FCM.Rec.f Nat.isSetℕ (indicator v) 0 _+_
    Nat.+-comm Nat.+-zero (λ _ → refl) Nat.+-assoc

  power : Monomial → ℕ → Monomial
  power m zero = FCM.ε
  power m (suc n) = m FCM.· power m n

  multiplicity-power : (v : I) (m : Monomial) (n : ℕ)
    → multiplicity v (power m n) ≡ n · multiplicity v m
  multiplicity-power v m zero = refl
  multiplicity-power v m (suc n) = cong (multiplicity v m +_) (multiplicity-power v m n)

  generator-power-self : (v : I) (n : ℕ)
    → multiplicity v (power FCM.⟦ v ⟧ n) ≡ n
  generator-power-self v n = multiplicity-power v FCM.⟦ v ⟧ n
    ∙ cong (n ·_) (indicator-self v) ∙ Nat.·-identityʳ n

  generator-power-other : (v w : I) → ¬ (v ≡ w) → (n : ℕ)
    → multiplicity v (power FCM.⟦ w ⟧ n) ≡ 0
  generator-power-other v w different n = multiplicity-power v FCM.⟦ w ⟧ n
    ∙ cong (n ·_) (indicator-other v w different) ∙ sym (Nat.0≡m·0 n)

  contribution : I → Monomial → ℕ
  contribution v m = cost v · Binary.popcount (multiplicity v m)

  weightFrom : List I → Monomial → ℕ
  weightFrom [] m = 0
  weightFrom (v ∷ vs) m = contribution v m + weightFrom vs m

  weight-empty : (vs : List I) → weightFrom vs FCM.ε ≡ 0
  weight-empty [] = refl
  weight-empty (v ∷ vs) = cong₂ _+_ (sym (Nat.0≡m·0 (cost v))) (weight-empty vs)

  weight-append : (xs ys : List I) (m : Monomial)
    → weightFrom (xs ++ ys) m ≡ weightFrom xs m + weightFrom ys m
  weight-append [] ys m = refl
  weight-append (v ∷ xs) ys m = cong (contribution v m +_) (weight-append xs ys m)
    ∙ Nat.+-assoc (contribution v m) (weightFrom xs m) (weightFrom ys m)

  contribution-product : (v : I) (m n : Monomial)
    → contribution v (m FCM.· n) ≤ contribution v m + contribution v n
  contribution-product v m n = subst (contribution v (m FCM.· n) ≤_)
    (sym (Nat.·-distribˡ (cost v) (Binary.popcount (multiplicity v m)) (Binary.popcount (multiplicity v n))))
    (≤-·ˡ {k = cost v} (Binary.popcount-subadditive (multiplicity v m) (multiplicity v n)))

  weight-product : (vs : List I) (m n : Monomial)
    → weightFrom vs (m FCM.· n) ≤ weightFrom vs m + weightFrom vs n
  weight-product [] m n = ≤-refl
  weight-product (v ∷ vs) m n = subst (weightFrom (v ∷ vs) (m FCM.· n) ≤_)
    (sum-interchange (contribution v m) (contribution v n) (weightFrom vs m) (weightFrom vs n))
    (≤-+-≤ (contribution-product v m n) (weight-product vs m n))

  contribution-square : (v : I) (m : Monomial)
    → contribution v (m FCM.· m) ≡ contribution v m
  contribution-square v m = cong (cost v ·_) (Binary.popcount-doubled-sum (multiplicity v m))

  weight-square : (vs : List I) (m : Monomial)
    → weightFrom vs (m FCM.· m) ≡ weightFrom vs m
  weight-square [] m = refl
  weight-square (v ∷ vs) m = cong₂ _+_ (contribution-square v m) (weight-square vs m)

  contribution-power-two : (v : I) (m : Monomial) (k : ℕ)
    → contribution v (power m (CF.twoPower k)) ≡ contribution v m
  contribution-power-two v m k = cong (cost v ·_)
    (cong Binary.popcount (multiplicity-power v m (CF.twoPower k))
      ∙ Binary.popcount-twoPower-times k (multiplicity v m))

  weight-power-two : (vs : List I) (m : Monomial) (k : ℕ)
    → weightFrom vs (power m (CF.twoPower k)) ≡ weightFrom vs m
  weight-power-two [] m k = refl
  weight-power-two (v ∷ vs) m k = cong₂ _+_
    (contribution-power-two v m k) (weight-power-two vs m k)
