{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49PolynomialSplits where

-- Identification of the symbolic projected Milnor insertion with the
-- kernel-checked finite functional. The polynomial ring and every
-- characteristic-two/binomial/normalization bridge are proved inputs.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _∸_)
  renaming (_+_ to _+ℕ_; _·_ to _·ℕ_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤SumLeft; ≤SumRight;
  ≤-trans; ≤<-trans; <-suc)
open import Cubical.Data.Bool.Base
open import Cubical.Data.List.Base using ([])
import Cubical.Data.FinData as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.BigOps
open import HopfInvariantOne.Algebra.BooleanReflection
open import HopfInvariantOne.Algebra.Cobar49Support
open import HopfInvariantOne.Algebra.Cobar49Check
open import HopfInvariantOne.Algebra.Cobar49Enumeration
open import HopfInvariantOne.Algebra.Cobar49Coefficients
open import HopfInvariantOne.Algebra.Cobar49Polynomial
open import HopfInvariantOne.Algebra.Cobar49PolynomialBasis
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorBinomial as MB
import HopfInvariantOne.Algebra.Cobar49Coverage as Coverage

open P
open Exponentiation PolynomialRing
module M = MP.InRing PolynomialRing
module MB₂ = MB.InCharacteristicTwo PolynomialRing polynomial-characteristic-two
module Cover = Coverage.InRing PolynomialRing

splitLeft splitMiddle splitRight : ℕ → ℕ → ℕ → ℕ → Polynomial
splitLeft a b c d = (M.deltaProjection X₁ X₂ (MP.monomial a b []) · (X₃ ^ c)) · (X₄ ^ d)
splitMiddle a b c d = ((X₁ ^ c) · M.deltaProjection X₂ X₃ (MP.monomial a b [])) · (X₄ ^ d)
splitRight a b c d = ((X₁ ^ c) · (X₂ ^ d)) · M.deltaProjection X₃ X₄ (MP.monomial a b [])

private
  l r : ℕ → ℕ → ℕ → ℕ
  l a b i = i +ℕ 2 ·ℕ b
  r a b i = (a ∸ i) +ℕ b

  deltaTerms : Polynomial → Polynomial → (a b : ℕ) → F.FinVec Polynomial (suc a)
  deltaTerms X Y a b i =
    (CS.coefficient (choose₂ a (F.toℕ i)) · (X ^ l a b (F.toℕ i)))
      · (Y ^ r a b (F.toℕ i))

  leftTerm middleTerm rightTerm : ℕ → ℕ → ℕ → ℕ → ℕ → Polynomial
  leftTerm a b c d i =
    CS.coefficient (choose₂ a i) · ((((X₁ ^ l a b i) · (X₂ ^ r a b i)) · (X₃ ^ c)) · (X₄ ^ d))
  middleTerm a b c d i =
    CS.coefficient (choose₂ a i) · ((((X₁ ^ c) · (X₂ ^ l a b i)) · (X₃ ^ r a b i)) · (X₄ ^ d))
  rightTerm a b c d i =
    CS.coefficient (choose₂ a i) · ((((X₁ ^ c) · (X₂ ^ d)) · (X₃ ^ l a b i)) · (X₄ ^ r a b i))

  move-coefficient-left : (a b c d e : Polynomial)
    → (((a · b) · c) · d) · e ≡ a · (((b · c) · d) · e)
  move-coefficient-left a b c d e =
    cong (λ z → (z · d) · e) (sym (·Assoc a b c))
    ∙ cong (_· e) (sym (·Assoc a (b · c) d))
    ∙ sym (·Assoc a ((b · c) · d) e)

  move-coefficient-middle : (a b c d e : Polynomial)
    → (b · ((a · c) · d)) · e ≡ a · (((b · c) · d) · e)
  move-coefficient-middle a b c d e =
    cong (_· e) (·Assoc b (a · c) d)
    ∙ cong (λ z → (z · d) · e)
        (·Assoc b a c ∙ cong (_· c) (·Comm b a))
    ∙ move-coefficient-left a b c d e

  move-coefficient-right : (a b c d e : Polynomial)
    → (b · c) · ((a · d) · e) ≡ a · (((b · c) · d) · e)
  move-coefficient-right a b c d e =
    ·Assoc (b · c) (a · d) e
    ∙ cong (_· e) (·Assoc (b · c) a d)
    ∙ cong (λ z → (z · d) · e) (·Comm (b · c) a)
    ∙ cong (_· e) (sym (·Assoc a (b · c) d))
    ∙ sym (·Assoc a ((b · c) · d) e)

splitLeft-expansion : (a b c d : ℕ)
  → splitLeft a b c d ≡ PS.∑ {n = suc a} (λ i → leftTerm a b c d (F.toℕ i))
splitLeft-expansion a b c d =
  cong (λ z → (z · (X₃ ^ c)) · (X₄ ^ d))
    (MB₂.projected-coproduct-binomial X₁ X₂ a b)
  ∙ cong (_· (X₄ ^ d)) (PS.∑Mulldist (X₃ ^ c) (deltaTerms X₁ X₂ a b))
  ∙ PS.∑Mulldist (X₄ ^ d) (λ i → deltaTerms X₁ X₂ a b i · (X₃ ^ c))
  ∙ PS.∑Ext {n = suc a} (λ i → move-coefficient-left
      (CS.coefficient (choose₂ a (F.toℕ i))) (X₁ ^ l a b (F.toℕ i))
      (X₂ ^ r a b (F.toℕ i)) (X₃ ^ c) (X₄ ^ d))

splitMiddle-expansion : (a b c d : ℕ)
  → splitMiddle a b c d ≡ PS.∑ {n = suc a} (λ i → middleTerm a b c d (F.toℕ i))
splitMiddle-expansion a b c d =
  cong (λ z → ((X₁ ^ c) · z) · (X₄ ^ d))
    (MB₂.projected-coproduct-binomial X₂ X₃ a b)
  ∙ cong (_· (X₄ ^ d)) (PS.∑Mulrdist (X₁ ^ c) (deltaTerms X₂ X₃ a b))
  ∙ PS.∑Mulldist (X₄ ^ d) (λ i → (X₁ ^ c) · deltaTerms X₂ X₃ a b i)
  ∙ PS.∑Ext {n = suc a} (λ i → move-coefficient-middle
      (CS.coefficient (choose₂ a (F.toℕ i))) (X₁ ^ c)
      (X₂ ^ l a b (F.toℕ i)) (X₃ ^ r a b (F.toℕ i)) (X₄ ^ d))

splitRight-expansion : (a b c d : ℕ)
  → splitRight a b c d ≡ PS.∑ {n = suc a} (λ i → rightTerm a b c d (F.toℕ i))
splitRight-expansion a b c d =
  cong (((X₁ ^ c) · (X₂ ^ d)) ·_)
    (MB₂.projected-coproduct-binomial X₃ X₄ a b)
  ∙ PS.∑Mulrdist ((X₁ ^ c) · (X₂ ^ d)) (deltaTerms X₃ X₄ a b)
  ∙ PS.∑Ext {n = suc a} (λ i → move-coefficient-right
      (CS.coefficient (choose₂ a (F.toℕ i))) (X₁ ^ c) (X₂ ^ d)
      (X₃ ^ l a b (F.toℕ i)) (X₄ ^ r a b (F.toℕ i)))

splitLeft-evaluation : (a b c d : ℕ) → a < 50
  → evaluate (splitLeft a b c d) ≡ splitValue (λ l r → support l r c d) a b
splitLeft-evaluation a b c d bound =
  cong evaluate (splitLeft-expansion a b c d)
  ∙ evaluate-natural-sum (suc a) (leftTerm a b c d)
  ∙ parityBelow-cong (suc a) (λ i → evaluate (leftTerm a b c d i))
      (λ i → choose₂ a i and support (l a b i) (r a b i) c d) (λ i _ →
      evaluate-coefficient (choose₂ a i)
        ((((X₁ ^ l a b i) · (X₂ ^ r a b i)) · (X₃ ^ c)) · (X₄ ^ d))
      ∙ cong (choose₂ a i and_)
          (evaluate-four-powers (l a b i) (r a b i) c d))
  ∙ sym (splitValue-unreduced-binomial (λ l r → support l r c d) a b bound
      (λ r → support-zero₁ r c d) (λ l → support-zero₂ l c d))

splitMiddle-evaluation : (a b c d : ℕ) → a < 50
  → evaluate (splitMiddle a b c d) ≡ splitValue (λ l r → support c l r d) a b
splitMiddle-evaluation a b c d bound =
  cong evaluate (splitMiddle-expansion a b c d)
  ∙ evaluate-natural-sum (suc a) (middleTerm a b c d)
  ∙ parityBelow-cong (suc a) (λ i → evaluate (middleTerm a b c d i))
      (λ i → choose₂ a i and support c (l a b i) (r a b i) d) (λ i _ →
      evaluate-coefficient (choose₂ a i)
        ((((X₁ ^ c) · (X₂ ^ l a b i)) · (X₃ ^ r a b i)) · (X₄ ^ d))
      ∙ cong (choose₂ a i and_)
          (evaluate-four-powers c (l a b i) (r a b i) d))
  ∙ sym (splitValue-unreduced-binomial (λ l r → support c l r d) a b bound
      (λ r → support-zero₂ c r d) (λ l → support-zero₃ c l d))

splitRight-evaluation : (a b c d : ℕ) → a < 50
  → evaluate (splitRight a b c d) ≡ splitValue (λ l r → support c d l r) a b
splitRight-evaluation a b c d bound =
  cong evaluate (splitRight-expansion a b c d)
  ∙ evaluate-natural-sum (suc a) (rightTerm a b c d)
  ∙ parityBelow-cong (suc a) (λ i → evaluate (rightTerm a b c d i))
      (λ i → choose₂ a i and support c d (l a b i) (r a b i)) (λ i _ →
      evaluate-coefficient (choose₂ a i)
        ((((X₁ ^ c) · (X₂ ^ d)) · (X₃ ^ l a b i)) · (X₄ ^ r a b i))
      ∙ cong (choose₂ a i and_)
          (evaluate-four-powers c d (l a b i) (r a b i)))
  ∙ sym (splitValue-unreduced-binomial (λ l r → support c d l r) a b bound
      (λ r → support-zero₃ c d r) (λ l → support-zero₄ c d l))

pureFormula-evaluation : (a b c : ℕ) → a < 50 → b < 50 → c < 50
  → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ a b c) ≡ pureValue a b c
pureFormula-evaluation a b c ba bb bc =
  cong evaluate (λ i →
    (M.triple (sym (M.deltaProjection-pure X₁ X₂ a) i) (X₃ ^ b) (X₄ ^ c)
      + M.triple (X₁ ^ a) (sym (M.deltaProjection-pure X₂ X₃ b) i) (X₄ ^ c))
      + M.triple (X₁ ^ a) (X₂ ^ b) (sym (M.deltaProjection-pure X₃ X₄ c) i))
  ∙ cong₂ _⊕_ (cong₂ _⊕_ (splitLeft-evaluation a 0 b c ba)
      (splitMiddle-evaluation b 0 a c bb)) (splitRight-evaluation c 0 a b bc)

mixedLeftFormula-evaluation : (a b c d : ℕ) → a < 50
  → evaluate (M.mixedLeftFormula X₁ X₂ X₃ X₄ a b c d)
    ≡ mixedValue left a (suc b) c d
mixedLeftFormula-evaluation a b c d bound =
  cong evaluate (cong (λ z → (z · (X₃ ^ c)) · (X₄ ^ d))
    (sym (M.deltaProjection-xy X₁ X₂ a (suc b))))
  ∙ splitLeft-evaluation a (suc b) c d bound

mixedMiddleFormula-evaluation : (a b c d : ℕ) → a < 50
  → evaluate (M.mixedMiddleFormula X₁ X₂ X₃ X₄ a b c d)
    ≡ mixedValue middle a (suc b) c d
mixedMiddleFormula-evaluation a b c d bound =
  cong evaluate (cong (λ z → ((X₁ ^ c) · z) · (X₄ ^ d))
    (sym (M.deltaProjection-xy X₂ X₃ a (suc b))))
  ∙ splitMiddle-evaluation a (suc b) c d bound

mixedRightFormula-evaluation : (a b c d : ℕ) → a < 50
  → evaluate (M.mixedRightFormula X₁ X₂ X₃ X₄ a b c d)
    ≡ mixedValue right a (suc b) c d
mixedRightFormula-evaluation a b c d bound =
  cong evaluate (cong (((X₁ ^ c) · (X₂ ^ d)) ·_)
    (sym (M.deltaProjection-xy X₃ X₄ a (suc b))))
  ∙ splitRight-evaluation a (suc b) c d bound

private
  firstBound : (a b c : ℕ) → a +ℕ b +ℕ c ≡ 49 → a < 50
  firstBound a b c total = ≤<-trans
    (subst (a ≤_) total (≤-trans ≤SumLeft ≤SumLeft)) <-suc

  secondBound : (a b c : ℕ) → a +ℕ b +ℕ c ≡ 49 → b < 50
  secondBound a b c total = ≤<-trans
    (subst (b ≤_) total (≤-trans (≤SumRight {n = b} {k = a}) ≤SumLeft)) <-suc

  thirdBound : (a b c : ℕ) → a +ℕ b +ℕ c ≡ 49 → c < 50
  thirdBound a b c total = ≤<-trans
    (subst (c ≤_) total (≤SumRight {n = c} {k = a +ℕ b})) <-suc

  mixedBound : (a b c d : ℕ) → a +ℕ 3 ·ℕ suc b +ℕ suc c +ℕ suc d ≡ 49
    → a < 50
  mixedBound a b c d total = ≤<-trans
    (subst (a ≤_) total (≤-trans ≤SumLeft (≤-trans ≤SumLeft ≤SumLeft))) <-suc

relevant-formula-evaluation : (column : RelevantColumn)
  → evaluate (Cover.relevantFormula X₁ X₂ X₃ X₄ column) ≡ relevantValue column
relevant-formula-evaluation (pure a b c total) =
  pureFormula-evaluation (suc a) (suc b) (suc c)
    (firstBound (suc a) (suc b) (suc c) total)
    (secondBound (suc a) (suc b) (suc c) total)
    (thirdBound (suc a) (suc b) (suc c) total)
relevant-formula-evaluation (mixed left a b c d total) =
  mixedLeftFormula-evaluation a b (suc c) (suc d) (mixedBound a b c d total)
relevant-formula-evaluation (mixed middle a b c d total) =
  mixedMiddleFormula-evaluation a b (suc c) (suc d) (mixedBound a b c d total)
relevant-formula-evaluation (mixed right a b c d total) =
  mixedRightFormula-evaluation a b (suc c) (suc d) (mixedBound a b c d total)

relevant-formula-annihilated : (column : RelevantColumn)
  → evaluate (Cover.relevantFormula X₁ X₂ X₃ X₄ column) ≡ false
relevant-formula-annihilated column = relevant-formula-evaluation column
  ∙ relevantValue-zero column

-- Every arbitrary positive Milnor monomial triple of total degree 49,
-- including generators of arbitrarily high index, is covered here.
degree49-projection-annihilated : (m n p : MP.MilnorMonomial)
  → 0 < Coverage.degree m → 0 < Coverage.degree n → 0 < Coverage.degree p
  → Coverage.degree m +ℕ Coverage.degree n +ℕ Coverage.degree p ≡ 49
  → evaluate (M.columnProjection X₁ X₂ X₃ X₄ m n p) ≡ false
degree49-projection-annihilated = Cover.column49-elim X₁ X₂ X₃ X₄
  (λ x → evaluate x ≡ false) refl relevant-formula-annihilated
