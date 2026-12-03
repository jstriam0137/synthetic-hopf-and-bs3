{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49AllDegrees where

-- The support has total degree exactly 49.  Binomial expansion therefore
-- annihilates all other degrees as well as all unit-slot columns.  This
-- upgrades the finite positive degree-49 certificate to every Milnor
-- monomial triple, without a homogeneity or normalization hypothesis.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _∸_; _≡ᵇ_)
  renaming (_+_ to _+ℕ_; _·_ to _·ℕ_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using
  (_<_; _≤_; <-suc; <-trans; pred-≤-pred; ≤-∸-+-cancel)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (and-zeroʳ)
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData as F
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.CommRing
open import Cubical.Tactics.NatSolver
open import HopfInvariantOne.Algebra.BooleanReflection
open import HopfInvariantOne.Algebra.Cobar49Support
open import HopfInvariantOne.Algebra.Cobar49Check using (Position; left; middle; right)
open import HopfInvariantOne.Algebra.Cobar49Enumeration using (RelevantColumn; pure; mixed)
open import HopfInvariantOne.Algebra.Cobar49Coefficients
open import HopfInvariantOne.Algebra.Cobar49Polynomial
open import HopfInvariantOne.Algebra.Cobar49PolynomialBasis
import HopfInvariantOne.Algebra.Cobar49PolynomialSplits as S
import HopfInvariantOne.Algebra.MilnorProjection as MP

open P
open Exponentiation PolynomialRing
module M = MP.InRing PolynomialRing

private
  unequal-boolean : (m n : ℕ) → (m ≡ n → Empty.⊥) → (m ≡ᵇ n) ≡ false
  unequal-boolean zero zero ne = Empty.rec (ne refl)
  unequal-boolean zero (suc n) ne = refl
  unequal-boolean (suc m) zero ne = refl
  unequal-boolean (suc m) (suc n) ne = unequal-boolean m n (λ p → ne (cong suc p))

support-off-total : (a b c d : ℕ)
  → (a +ℕ b +ℕ c +ℕ d ≡ 49 → Empty.⊥) → support a b c d ≡ false
support-off-total zero b c d ne = support-zero₁ b c d
support-off-total (suc a) zero c d ne = support-zero₂ (suc a) c d
support-off-total (suc a) (suc b) zero d ne = support-zero₃ (suc a) (suc b) d
support-off-total (suc a) (suc b) (suc c) zero ne = refl
support-off-total (suc a) (suc b) (suc c) (suc d) ne =
  cong (_and memberNat (suc c) (supportRow (suc a) (suc b)))
    (unequal-boolean (suc a +ℕ suc b +ℕ suc c +ℕ suc d) 49 ne)

supportAt : Position → ℕ → ℕ → ℕ → ℕ → Bool
supportAt left c d l r = support l r c d
supportAt middle c d l r = support c l r d
supportAt right c d l r = support c d l r

splitAt : Position → ℕ → ℕ → ℕ → ℕ → Polynomial
splitAt left = S.splitLeft
splitAt middle = S.splitMiddle
splitAt right = S.splitRight

private
  l r : ℕ → ℕ → ℕ → ℕ
  l a b i = i +ℕ 2 ·ℕ b
  r a b i = (a ∸ i) +ℕ b

  term : Position → ℕ → ℕ → ℕ → ℕ → ℕ → Polynomial
  term left a b c d i = CS.coefficient (choose₂ a i)
    · ((((X₁ ^ l a b i) · (X₂ ^ r a b i)) · (X₃ ^ c)) · (X₄ ^ d))
  term middle a b c d i = CS.coefficient (choose₂ a i)
    · ((((X₁ ^ c) · (X₂ ^ l a b i)) · (X₃ ^ r a b i)) · (X₄ ^ d))
  term right a b c d i = CS.coefficient (choose₂ a i)
    · ((((X₁ ^ c) · (X₂ ^ d)) · (X₃ ^ l a b i)) · (X₄ ^ r a b i))

  expansion : (p : Position) (a b c d : ℕ)
    → splitAt p a b c d ≡ PS.∑ {n = suc a} (λ i → term p a b c d (F.toℕ i))
  expansion left = S.splitLeft-expansion
  expansion middle = S.splitMiddle-expansion
  expansion right = S.splitRight-expansion

  term-evaluation : (p : Position) (a b c d i : ℕ)
    → evaluate (term p a b c d i)
      ≡ choose₂ a i and supportAt p c d (l a b i) (r a b i)
  term-evaluation left a b c d i = evaluate-coefficient (choose₂ a i)
    ((((X₁ ^ l a b i) · (X₂ ^ r a b i)) · (X₃ ^ c)) · (X₄ ^ d))
    ∙ cong (choose₂ a i and_) (evaluate-four-powers (l a b i) (r a b i) c d)
  term-evaluation middle a b c d i = evaluate-coefficient (choose₂ a i)
    ((((X₁ ^ c) · (X₂ ^ l a b i)) · (X₃ ^ r a b i)) · (X₄ ^ d))
    ∙ cong (choose₂ a i and_) (evaluate-four-powers c (l a b i) (r a b i) d)
  term-evaluation right a b c d i = evaluate-coefficient (choose₂ a i)
    ((((X₁ ^ c) · (X₂ ^ d)) · (X₃ ^ l a b i)) · (X₄ ^ r a b i))
    ∙ cong (choose₂ a i and_) (evaluate-four-powers c d (l a b i) (r a b i))

splitAt-unbounded-evaluation : (p : Position) (a b c d : ℕ)
  → evaluate (splitAt p a b c d) ≡ unreducedSplitValue (supportAt p c d) a b
splitAt-unbounded-evaluation p a b c d = cong evaluate (expansion p a b c d)
  ∙ evaluate-natural-sum (suc a) (term p a b c d)
  ∙ parityBelow-cong (suc a) (λ i → evaluate (term p a b c d i))
      (λ i → choose₂ a i and supportAt p c d (l a b i) (r a b i))
      (λ i _ → term-evaluation p a b c d i)

private
  parityBelow-zero : (n : ℕ) (f : ℕ → Bool)
    → ((i : ℕ) → i < n → f i ≡ false) → parityBelow n f ≡ false
  parityBelow-zero zero f eq = refl
  parityBelow-zero (suc n) f eq = cong₂ _⊕_ (eq n <-suc)
    (parityBelow-zero n f (λ i bound → eq i (<-trans bound <-suc)))

  split-zero : (p : Position) (a b c d : ℕ)
    → ((i : ℕ) → i ≤ a → supportAt p c d (l a b i) (r a b i) ≡ false)
    → evaluate (splitAt p a b c d) ≡ false
  split-zero p a b c d eq = splitAt-unbounded-evaluation p a b c d
    ∙ parityBelow-zero (suc a)
      (λ i → choose₂ a i and supportAt p c d (l a b i) (r a b i))
      (λ i bound → cong (choose₂ a i and_) (eq i (pred-≤-pred bound))
        ∙ and-zeroʳ (choose₂ a i))

  pair-degree : (a b i : ℕ) → i ≤ a → l a b i +ℕ r a b i ≡ a +ℕ 3 ·ℕ b
  pair-degree a b i bound = rearrange i (a ∸ i) b
    ∙ cong (_+ℕ 3 ·ℕ b) (≤-∸-+-cancel bound)
    where
    rearrange : (i j b : ℕ) → (i +ℕ 2 ·ℕ b) +ℕ (j +ℕ b) ≡ (j +ℕ i) +ℕ 3 ·ℕ b
    rearrange i j b = solveℕ!

  middle-degree : (l r c d : ℕ) → c +ℕ l +ℕ r +ℕ d ≡ (l +ℕ r) +ℕ c +ℕ d
  middle-degree l r c d = solveℕ!

  right-degree : (l r c d : ℕ) → c +ℕ d +ℕ l +ℕ r ≡ (l +ℕ r) +ℕ c +ℕ d
  right-degree l r c d = solveℕ!

  off-total : (p : Position) (a b c d i : ℕ) → i ≤ a
    → (a +ℕ 3 ·ℕ b +ℕ c +ℕ d ≡ 49 → Empty.⊥)
    → supportAt p c d (l a b i) (r a b i) ≡ false
  off-total left a b c d i bound ne = support-off-total (l a b i) (r a b i) c d
    (λ eq → ne (sym (cong (λ z → z +ℕ c +ℕ d) (pair-degree a b i bound)) ∙ eq))
  off-total middle a b c d i bound ne = support-off-total c (l a b i) (r a b i) d
    (λ eq → ne (sym (middle-degree (l a b i) (r a b i) c d
      ∙ cong (λ z → z +ℕ c +ℕ d) (pair-degree a b i bound)) ∙ eq))
  off-total right a b c d i bound ne = support-off-total c d (l a b i) (r a b i)
    (λ eq → ne (sym (right-degree (l a b i) (r a b i) c d
      ∙ cong (λ z → z +ℕ c +ℕ d) (pair-degree a b i bound)) ∙ eq))

splitAt-off-total : (p : Position) (a b c d : ℕ)
  → (a +ℕ 3 ·ℕ b +ℕ c +ℕ d ≡ 49 → Empty.⊥)
  → evaluate (splitAt p a b c d) ≡ false
splitAt-off-total p a b c d ne = split-zero p a b c d
  (λ i bound → off-total p a b c d i bound ne)

private
  fixed-zero₁ : (p : Position) (d l r : ℕ) → supportAt p 0 d l r ≡ false
  fixed-zero₁ left d l r = support-zero₃ l r d
  fixed-zero₁ middle d l r = support-zero₁ l r d
  fixed-zero₁ right d l r = support-zero₁ d l r

  fixed-zero₂ : (p : Position) (c l r : ℕ) → supportAt p c 0 l r ≡ false
  fixed-zero₂ left c l r = support-zero₄ l r c
  fixed-zero₂ middle c l r = support-zero₄ c l r
  fixed-zero₂ right c l r = support-zero₂ c l r

  pair-zero : (p : Position) (c d : ℕ) → supportAt p c d 0 0 ≡ false
  pair-zero left c d = support-zero₁ 0 c d
  pair-zero middle c d = support-zero₂ c 0 d
  pair-zero right c d = support-zero₄ c d 0

splitAt-fixed-zero₁ : (p : Position) (a b d : ℕ) → evaluate (splitAt p a b 0 d) ≡ false
splitAt-fixed-zero₁ p a b d = split-zero p a b 0 d
  (λ i _ → fixed-zero₁ p d (l a b i) (r a b i))

splitAt-fixed-zero₂ : (p : Position) (a b c : ℕ) → evaluate (splitAt p a b c 0) ≡ false
splitAt-fixed-zero₂ p a b c = split-zero p a b c 0
  (λ i _ → fixed-zero₂ p c (l a b i) (r a b i))

splitAt-unit : (p : Position) (c d : ℕ) → evaluate (splitAt p 0 0 c d) ≡ false
splitAt-unit p c d = splitAt-unbounded-evaluation p 0 0 c d
  ∙ cong (_⊕ false) (pair-zero p c d)

private
  pure-from-splits : (a b c : ℕ)
    → evaluate (splitAt left a 0 b c) ≡ false
    → evaluate (splitAt middle b 0 a c) ≡ false
    → evaluate (splitAt right c 0 a b) ≡ false
    → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ a b c) ≡ false
  pure-from-splits a b c pl pm pr =
    cong evaluate (λ i →
      (M.triple (sym (M.deltaProjection-pure X₁ X₂ a) i) (X₃ ^ b) (X₄ ^ c)
        + M.triple (X₁ ^ a) (sym (M.deltaProjection-pure X₂ X₃ b) i) (X₄ ^ c))
        + M.triple (X₁ ^ a) (X₂ ^ b) (sym (M.deltaProjection-pure X₃ X₄ c) i))
    ∙ cong₂ _⊕_ (cong₂ _⊕_ pl pm) pr

  pure-degree-left : (a b c : ℕ) → a +ℕ 3 ·ℕ 0 +ℕ b +ℕ c ≡ a +ℕ b +ℕ c
  pure-degree-left a b c = solveℕ!
  pure-degree-middle : (a b c : ℕ) → b +ℕ 3 ·ℕ 0 +ℕ a +ℕ c ≡ a +ℕ b +ℕ c
  pure-degree-middle a b c = solveℕ!
  pure-degree-right : (a b c : ℕ) → c +ℕ 3 ·ℕ 0 +ℕ a +ℕ b ≡ a +ℕ b +ℕ c
  pure-degree-right a b c = solveℕ!

pureFormula-off-total : (a b c : ℕ) → (a +ℕ b +ℕ c ≡ 49 → Empty.⊥)
  → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ a b c) ≡ false
pureFormula-off-total a b c ne = pure-from-splits a b c
  (splitAt-off-total left a 0 b c (λ eq → ne (sym (pure-degree-left a b c) ∙ eq)))
  (splitAt-off-total middle b 0 a c (λ eq → ne (sym (pure-degree-middle a b c) ∙ eq)))
  (splitAt-off-total right c 0 a b (λ eq → ne (sym (pure-degree-right a b c) ∙ eq)))

private
  pure-zero₁ : (b c : ℕ) → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ 0 b c) ≡ false
  pure-zero₁ b c = pure-from-splits 0 b c (splitAt-unit left b c)
    (splitAt-fixed-zero₁ middle b 0 c) (splitAt-fixed-zero₁ right c 0 b)

  pure-zero₂ : (a c : ℕ) → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ a 0 c) ≡ false
  pure-zero₂ a c = pure-from-splits a 0 c
    (splitAt-fixed-zero₁ left a 0 c) (splitAt-unit middle a c)
    (splitAt-fixed-zero₂ right c 0 a)

  pure-zero₃ : (a b : ℕ) → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ a b 0) ≡ false
  pure-zero₃ a b = pure-from-splits a b 0
    (splitAt-fixed-zero₂ left a 0 b) (splitAt-fixed-zero₂ middle b 0 a)
    (splitAt-unit right a b)

  pure-positive-total : (a b c : ℕ) → suc a +ℕ suc b +ℕ suc c ≡ 49
    → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ (suc a) (suc b) (suc c)) ≡ false
  pure-positive-total a b c eq = S.relevant-formula-annihilated (pure a b c eq)

module PureCases (f : ℕ → ℕ → ℕ → Bool)
  (zero₁ : (b c : ℕ) → f 0 b c ≡ false)
  (zero₂ : (a c : ℕ) → f a 0 c ≡ false)
  (zero₃ : (a b : ℕ) → f a b 0 ≡ false)
  (on-total : (a b c : ℕ) → suc a +ℕ suc b +ℕ suc c ≡ 49
    → f (suc a) (suc b) (suc c) ≡ false)
  (off : (a b c : ℕ) → (a +ℕ b +ℕ c ≡ 49 → Empty.⊥) → f a b c ≡ false) where
  all : (a b c : ℕ) → f a b c ≡ false
  all zero b c = zero₁ b c
  all (suc a) zero c = zero₂ (suc a) c
  all (suc a) (suc b) zero = zero₃ (suc a) (suc b)
  all (suc a) (suc b) (suc c) with Nat.discreteℕ (suc a +ℕ suc b +ℕ suc c) 49
  ... | yes eq = on-total a b c eq
  ... | no ne = off (suc a) (suc b) (suc c) ne

pureFormula-all : (a b c : ℕ) → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ a b c) ≡ false
pureFormula-all = PureCases.all (λ a b c → evaluate (M.pureColumnFormula X₁ X₂ X₃ X₄ a b c))
  pure-zero₁ pure-zero₂ pure-zero₃ pure-positive-total pureFormula-off-total

mixedFormula : Position → ℕ → ℕ → ℕ → ℕ → Polynomial
mixedFormula left = M.mixedLeftFormula X₁ X₂ X₃ X₄
mixedFormula middle = M.mixedMiddleFormula X₁ X₂ X₃ X₄
mixedFormula right = M.mixedRightFormula X₁ X₂ X₃ X₄

mixed-to-split : (p : Position) (a b c d : ℕ)
  → mixedFormula p a b c d ≡ splitAt p a (suc b) c d
mixed-to-split left a b c d = cong (λ z → (z · (X₃ ^ c)) · (X₄ ^ d))
  (sym (M.deltaProjection-xy X₁ X₂ a (suc b)))
mixed-to-split middle a b c d = cong (λ z → ((X₁ ^ c) · z) · (X₄ ^ d))
  (sym (M.deltaProjection-xy X₂ X₃ a (suc b)))
mixed-to-split right a b c d = cong (((X₁ ^ c) · (X₂ ^ d)) ·_)
  (sym (M.deltaProjection-xy X₃ X₄ a (suc b)))

private
  mixed-positive-total : (p : Position) (a b c d : ℕ)
    → a +ℕ 3 ·ℕ suc b +ℕ suc c +ℕ suc d ≡ 49
    → evaluate (mixedFormula p a b (suc c) (suc d)) ≡ false
  mixed-positive-total left a b c d eq = S.relevant-formula-annihilated (mixed left a b c d eq)
  mixed-positive-total middle a b c d eq = S.relevant-formula-annihilated (mixed middle a b c d eq)
  mixed-positive-total right a b c d eq = S.relevant-formula-annihilated (mixed right a b c d eq)

private
  mixed-zero₁ : (p : Position) (a b d : ℕ) → evaluate (mixedFormula p a b 0 d) ≡ false
  mixed-zero₁ p a b d = cong evaluate (mixed-to-split p a b 0 d)
    ∙ splitAt-fixed-zero₁ p a (suc b) d

  mixed-zero₂ : (p : Position) (a b c : ℕ) → evaluate (mixedFormula p a b c 0) ≡ false
  mixed-zero₂ p a b c = cong evaluate (mixed-to-split p a b c 0)
    ∙ splitAt-fixed-zero₂ p a (suc b) c

  mixed-off-total : (p : Position) (a b c d : ℕ)
    → (a +ℕ 3 ·ℕ suc b +ℕ c +ℕ d ≡ 49 → Empty.⊥)
    → evaluate (mixedFormula p a b c d) ≡ false
  mixed-off-total p a b c d ne = cong evaluate (mixed-to-split p a b c d)
    ∙ splitAt-off-total p a (suc b) c d ne

module MixedCases (f : ℕ → ℕ → ℕ → ℕ → Bool)
  (zero₁ : (a b d : ℕ) → f a b 0 d ≡ false)
  (zero₂ : (a b c : ℕ) → f a b c 0 ≡ false)
  (on-total : (a b c d : ℕ) → a +ℕ 3 ·ℕ suc b +ℕ suc c +ℕ suc d ≡ 49
    → f a b (suc c) (suc d) ≡ false)
  (off : (a b c d : ℕ) → (a +ℕ 3 ·ℕ suc b +ℕ c +ℕ d ≡ 49 → Empty.⊥)
    → f a b c d ≡ false) where
  all : (a b c d : ℕ) → f a b c d ≡ false
  all a b zero d = zero₁ a b d
  all a b (suc c) zero = zero₂ a b (suc c)
  all a b (suc c) (suc d)
    with Nat.discreteℕ (a +ℕ 3 ·ℕ suc b +ℕ suc c +ℕ suc d) 49
  ... | yes eq = on-total a b c d eq
  ... | no ne = off a b (suc c) (suc d) ne

mixedFormula-all : (p : Position) (a b c d : ℕ) → evaluate (mixedFormula p a b c d) ≡ false
mixedFormula-all p = MixedCases.all (λ a b c d → evaluate (mixedFormula p a b c d))
  (mixed-zero₁ p) (mixed-zero₂ p) (mixed-positive-total p) (mixed-off-total p)

reducedColumn-all : (m n p : MP.MilnorMonomial)
  → evaluate (M.reducedColumn X₁ X₂ X₃ X₄ m n p) ≡ false
reducedColumn-all (MP.monomial a b (h ∷ hs)) n p = refl
reducedColumn-all (MP.monomial a b []) (MP.monomial c d (h ∷ hs)) p = refl
reducedColumn-all (MP.monomial a b []) (MP.monomial c d []) (MP.monomial e f (h ∷ hs)) = refl
reducedColumn-all (MP.monomial a 0 []) (MP.monomial c 0 []) (MP.monomial e 0 []) = pureFormula-all a c e
reducedColumn-all (MP.monomial a (suc b) []) (MP.monomial c 0 []) (MP.monomial e 0 []) = mixedFormula-all left a b c e
reducedColumn-all (MP.monomial a 0 []) (MP.monomial c (suc d) []) (MP.monomial e 0 []) = mixedFormula-all middle c d a e
reducedColumn-all (MP.monomial a 0 []) (MP.monomial c 0 []) (MP.monomial e (suc f) []) = mixedFormula-all right e f a c
reducedColumn-all (MP.monomial a (suc b) []) (MP.monomial c (suc d) []) (MP.monomial e f []) = refl
reducedColumn-all (MP.monomial a (suc b) []) (MP.monomial c 0 []) (MP.monomial e (suc f) []) = refl
reducedColumn-all (MP.monomial a 0 []) (MP.monomial c (suc d) []) (MP.monomial e (suc f) []) = refl

all-monomial-projections-annihilated : (m n p : MP.MilnorMonomial)
  → evaluate (M.columnProjection X₁ X₂ X₃ X₄ m n p) ≡ false
all-monomial-projections-annihilated m n p =
  cong evaluate (M.column-reduction X₁ X₂ X₃ X₄ m n p) ∙ reducedColumn-all m n p
