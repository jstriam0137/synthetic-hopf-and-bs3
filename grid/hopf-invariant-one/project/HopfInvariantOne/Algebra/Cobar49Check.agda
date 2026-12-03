{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49Check where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _·_; _<ᵇ_)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.List.Base using (List)
open import HopfInvariantOne.Algebra.BooleanReflection
open import HopfInvariantOne.Algebra.Cobar49Support

-- Evaluation of the pure-x part of the reduced coproduct of x^a y^b.
-- Binomial parity is evaluated by the six-bit algorithm certified in
-- BooleanReflection. All exponents reached by the degree-49 checker are < 50.
splitValue : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool
splitValue f a b = parityBelow (suc a) λ i →
  (lucas6 a i and ((0 <ᵇ (i + 2 · b)) and (0 <ᵇ ((a ∸ i) + b))))
  and f (i + 2 · b) ((a ∸ i) + b)

pureValue : ℕ → ℕ → ℕ → Bool
pureValue a b c =
  (splitValue (λ l r → support l r b c) a 0 ⊕
   splitValue (λ l r → support a l r c) b 0) ⊕
   splitValue (λ l r → support a b l r) c 0

data Position : Type₀ where
  left middle right : Position

mixedValue : Position → ℕ → ℕ → ℕ → ℕ → Bool
mixedValue left   a b c d = splitValue (λ l r → support l r c d) a b
mixedValue middle a b c d = splitValue (λ l r → support c l r d) a b
mixedValue right  a b c d = splitValue (λ l r → support c d l r) a b

gate : Bool → Bool → Bool
gate true value = not value
gate false value = true

gate-sound : (valid value : Bool) → valid ≡ true
  → gate valid value ≡ true → value ≡ false
gate-sound true value p q = not-true value q
gate-sound false value p q = rec (false≢true p)

pureValid : Index 49 → Index 49 → Bool
pureValid ai bi = (suc (number ai) + suc (number bi)) <ᵇ 49

pureColumnValue : Index 49 → Index 49 → Bool
pureColumnValue ai bi = pureValue a b (49 ∸ (a + b)) where
  a = suc (number ai)
  b = suc (number bi)

pureEntry : Index 49 → Index 49 → Bool
pureEntry ai bi = gate (pureValid ai bi) (pureColumnValue ai bi)

pureCheck : Bool
pureCheck = allIndex 49 (λ ai → allIndex 49 (pureEntry ai))

pureCheck-passed : pureCheck ≡ true
pureCheck-passed = refl

pureColumns-annihilated : (ai bi : Index 49) → pureValid ai bi ≡ true
  → pureColumnValue ai bi ≡ false
pureColumns-annihilated ai bi valid = gate-sound _ _ valid
  (allIndex-sound 49 (pureEntry ai)
    (allIndex-sound 49 (λ ai → allIndex 49 (pureEntry ai)) pureCheck-passed ai) bi)

mixedValid : Index 49 → Index 49 → Index 49 → Bool
mixedValid ai bi ci =
  (number ai + 3 · suc (number bi) + suc (number ci)) <ᵇ 49

mixedColumnValue : Position → Index 49 → Index 49 → Index 49 → Bool
mixedColumnValue pos ai bi ci = mixedValue pos a b c (49 ∸ (a + 3 · b + c)) where
  a = number ai
  b = suc (number bi)
  c = suc (number ci)

mixedEntry : Position → Index 49 → Index 49 → Index 49 → Bool
mixedEntry pos ai bi ci =
  gate (mixedValid ai bi ci) (mixedColumnValue pos ai bi ci)

mixedCheck : Position → Bool
mixedCheck pos = allIndex 49 (λ bi → allIndex 49 (λ ai → allIndex 49 (mixedEntry pos ai bi)))

mixedLeft-passed : mixedCheck left ≡ true
mixedLeft-passed = refl

mixedMiddle-passed : mixedCheck middle ≡ true
mixedMiddle-passed = refl

mixedRight-passed : mixedCheck right ≡ true
mixedRight-passed = refl

mixedCheck-passed : (pos : Position) → mixedCheck pos ≡ true
mixedCheck-passed left = mixedLeft-passed
mixedCheck-passed middle = mixedMiddle-passed
mixedCheck-passed right = mixedRight-passed

mixedColumns-annihilated : (pos : Position) (ai bi ci : Index 49)
  → mixedValid ai bi ci ≡ true → mixedColumnValue pos ai bi ci ≡ false
mixedColumns-annihilated pos ai bi ci valid = gate-sound _ _ valid
  (allIndex-sound 49 (mixedEntry pos ai bi)
    (allIndex-sound 49 (λ ai → allIndex 49 (mixedEntry pos ai bi))
      (allIndex-sound 49
        (λ bi → allIndex 49 (λ ai → allIndex 49 (mixedEntry pos ai bi)))
        (mixedCheck-passed pos) bi) ai) ci)

-- The exact domain checked above. This is a reduced finite matrix, not
-- yet an identification with all columns of the Milnor cobar complex.
data CheckedColumn : Type₀ where
  pureColumn : (ai bi : Index 49) → pureValid ai bi ≡ true → CheckedColumn
  mixedColumn : (pos : Position) (ai bi ci : Index 49)
    → mixedValid ai bi ci ≡ true → CheckedColumn

columnValue : CheckedColumn → Bool
columnValue (pureColumn ai bi valid) = pureColumnValue ai bi
columnValue (mixedColumn pos ai bi ci valid) = mixedColumnValue pos ai bi ci

columnValue-zero : (column : CheckedColumn) → columnValue column ≡ false
columnValue-zero (pureColumn ai bi valid) = pureColumns-annihilated ai bi valid
columnValue-zero (mixedColumn pos ai bi ci valid) =
  mixedColumns-annihilated pos ai bi ci valid

finite-certificate-obstruction : (columns : List CheckedColumn)
  → parityList columnValue columns ≡ support 1 16 16 16 → ⊥
finite-certificate-obstruction columns equation =
  functional-obstruction columnValue columnValue-zero columns (equation ∙ target-value)

bitCount : Bool → ℕ
bitCount false = 0
bitCount true = 1

pureColumnCount : ℕ
pureColumnCount = sumIndex 49 (λ ai → sumIndex 49 (λ bi → bitCount (pureValid ai bi)))

pureColumnCount-correct : pureColumnCount ≡ 1128
pureColumnCount-correct = refl

mixedColumnCount : ℕ
mixedColumnCount = 3 · sumIndex 49 (λ bi → sumIndex 49 (λ ai →
  sumIndex 49 (λ ci → bitCount (mixedValid ai bi ci))))

mixedColumnCount-correct : mixedColumnCount ≡ 17280
mixedColumnCount-correct = refl
