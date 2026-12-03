{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49Enumeration where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _·_; _<ᵇ_)
open import Cubical.Data.Nat.Properties using (∸+)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤SumLeft; ≤SumRight; ≤-trans; ≤<-trans; <≤-trans; <-suc;
   <SumLeft; <→<ᵇ)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import HopfInvariantOne.Algebra.BooleanReflection
open import HopfInvariantOne.Algebra.Cobar49Check

trueFromWitness : (b : Bool) → Bool→Type b → b ≡ true
trueFromWitness false impossible = rec impossible
trueFromWitness true witness = refl

lessBoolean : {m n : ℕ} → m < n → (m <ᵇ n) ≡ true
lessBoolean {m} {n} p = trueFromWitness (m <ᵇ n) (<→<ᵇ p)

indexOf : (bound value : ℕ) → (value <ᵇ bound) ≡ true → Index bound
indexOf zero zero p = rec (false≢true p)
indexOf zero (suc value) p = rec (false≢true p)
indexOf (suc bound) zero p = first
indexOf (suc bound) (suc value) p = next (indexOf bound value p)

number-indexOf : (bound value : ℕ) (p : (value <ᵇ bound) ≡ true)
  → number (indexOf bound value p) ≡ value
number-indexOf zero zero p = rec (false≢true p)
number-indexOf zero (suc value) p = rec (false≢true p)
number-indexOf (suc bound) zero p = refl
number-indexOf (suc bound) (suc value) p = cong suc (number-indexOf bound value p)

-- Every positive ordered triple of total 49 occurs in the reflected
-- enumeration. The input is an arbitrary natural triple, not a member
-- of a supplied list or a bounded search result.
pure-all-positive-triples : (a b c : ℕ)
  → suc a + suc b + suc c ≡ 49
  → pureValue (suc a) (suc b) (suc c) ≡ false
pure-all-positive-triples a b c total = sym valuePath ∙ checked where
  used = suc a + suc b
  usedLess : used < 49
  usedLess = subst (used <_) total <SumLeft
  aLess : a < 49
  aLess = subst (suc a ≤_) total (≤-trans ≤SumLeft ≤SumLeft)
  bLess : b < 49
  bLess = subst (suc b ≤_) total
    (≤-trans (≤SumRight {n = suc b} {k = suc a})
      (≤SumLeft {n = used} {k = suc c}))
  ia = indexOf 49 a (lessBoolean aLess)
  ib = indexOf 49 b (lessBoolean bLess)
  pa = number-indexOf 49 a (lessBoolean aLess)
  pb = number-indexOf 49 b (lessBoolean bLess)
  valid : pureValid ia ib ≡ true
  valid = (λ i → (suc (pa i) + suc (pb i)) <ᵇ 49) ∙ lessBoolean usedLess
  remaining : 49 ∸ used ≡ suc c
  remaining = cong (_∸ used) (sym total) ∙ ∸+ (suc c) used
  valuePath : pureColumnValue ia ib ≡ pureValue (suc a) (suc b) (suc c)
  valuePath =
    (λ i → pureValue (suc (pa i)) (suc (pb i))
      (49 ∸ (suc (pa i) + suc (pb i))))
    ∙ cong (pureValue (suc a) (suc b)) remaining
  checked = pureColumns-annihilated ia ib valid

-- The same coverage theorem for one x^a y^(b+1) factor and two positive
-- pure factors, in any of the three positions.
mixed-all-degree49-descriptions : (pos : Position) (a b c d : ℕ)
  → a + 3 · suc b + suc c + suc d ≡ 49
  → mixedValue pos a (suc b) (suc c) (suc d) ≡ false
mixed-all-degree49-descriptions pos a b c d total = sym valuePath ∙ checked where
  used = a + 3 · suc b + suc c
  usedLess : used < 49
  usedLess = subst (used <_) total <SumLeft
  aLess : a < 49
  aLess = ≤<-trans (≤-trans ≤SumLeft ≤SumLeft) usedLess
  threeBound : suc b ≤ 3 · suc b
  threeBound = ≤SumLeft
  bLess : b < 49
  bLess = <≤-trans <-suc
    (subst (suc b ≤_) total
      (≤-trans threeBound
        (≤-trans (≤SumRight {n = 3 · suc b} {k = a})
          (≤-trans (≤SumLeft {n = a + 3 · suc b} {k = suc c})
            (≤SumLeft {n = used} {k = suc d})))))
  cLess : c < 49
  cLess = subst (suc c ≤_) total
    (≤-trans (≤SumRight {n = suc c} {k = a + 3 · suc b})
      (≤SumLeft {n = used} {k = suc d}))
  ia = indexOf 49 a (lessBoolean aLess)
  ib = indexOf 49 b (lessBoolean bLess)
  ic = indexOf 49 c (lessBoolean cLess)
  pa = number-indexOf 49 a (lessBoolean aLess)
  pb = number-indexOf 49 b (lessBoolean bLess)
  pc = number-indexOf 49 c (lessBoolean cLess)
  valid : mixedValid ia ib ic ≡ true
  valid = (λ i → (pa i + 3 · suc (pb i) + suc (pc i)) <ᵇ 49)
    ∙ lessBoolean usedLess
  remaining : 49 ∸ used ≡ suc d
  remaining = cong (_∸ used) (sym total) ∙ ∸+ (suc d) used
  valuePath : mixedColumnValue pos ia ib ic ≡ mixedValue pos a (suc b) (suc c) (suc d)
  valuePath =
    (λ i → mixedValue pos (pa i) (suc (pb i)) (suc (pc i))
      (49 ∸ (pa i + 3 · suc (pb i) + suc (pc i))))
    ∙ cong (mixedValue pos a (suc b) (suc c)) remaining
  checked = mixedColumns-annihilated pos ia ib ic valid

data RelevantColumn : Type₀ where
  pure : (a b c : ℕ) → suc a + suc b + suc c ≡ 49 → RelevantColumn
  mixed : (pos : Position) (a b c d : ℕ)
    → a + 3 · suc b + suc c + suc d ≡ 49 → RelevantColumn

relevantValue : RelevantColumn → Bool
relevantValue (pure a b c total) = pureValue (suc a) (suc b) (suc c)
relevantValue (mixed pos a b c d total) = mixedValue pos a (suc b) (suc c) (suc d)

relevantValue-zero : (column : RelevantColumn) → relevantValue column ≡ false
relevantValue-zero (pure a b c total) = pure-all-positive-triples a b c total
relevantValue-zero (mixed pos a b c d total) =
  mixed-all-degree49-descriptions pos a b c d total
