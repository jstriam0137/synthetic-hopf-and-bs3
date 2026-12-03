{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BinarySubset where

-- Arbitrary finite binary subsets, using the actual exterior-basis masks.
-- The first component is bit zero.  No bounded exhaustive computation is
-- used: all statements below are uniform in the number of bits.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; doubleℕ)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order
  using (_≤_; _<_; ≤-refl; ≤-suc; ≤-trans; suc-≤-suc;
    pred-≤-pred; zero-<suc; ¬-<-zero; ≤0→≡0; isProp≤)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP; Σ≡Prop)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as FinData
import Cubical.Data.BinNat.BinNat as Binary
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis public
  using (Mask; emptyMask)
open import HopfInvariantOne.Algebra.BooleanReflection using (half; odd)
import HopfInvariantOne.Algebra.LucasParity as Lucas
import HopfInvariantOne.Algebra.MayBinaryWeight as Weight
import HopfInvariantOne.Algebra.CubicFrobenius as CF

bitValue : {b : ℕ} → Mask b → ℕ
bitValue {zero} tt = zero
bitValue {suc b} (digit , rest) = Lucas.with-bit digit (bitValue rest)

numberTrue : {b : ℕ} → Mask b → ℕ
numberTrue {zero} tt = zero
numberTrue {suc b} (false , rest) = numberTrue rest
numberTrue {suc b} (true , rest) = suc (numberTrue rest)

-- The decoder is defined on every natural number.  The left inverse is
-- unconditional; the converse below uses the exact power-of-two bound.
bitsOf : (b : ℕ) → ℕ → Mask b
bitsOf zero n = tt
bitsOf (suc b) n = odd n , bitsOf b (half n)

bitsOf-value : (b : ℕ) (bits : Mask b) → bitsOf b (bitValue bits) ≡ bits
bitsOf-value zero tt = refl
bitsOf-value (suc b) (digit , rest) = ΣPathP
  (Lucas.odd-with-bit digit (bitValue rest) ,
   cong (bitsOf b) (Lucas.half-with-bit digit (bitValue rest))
     ∙ bitsOf-value b rest)

bitValue-injective : {b : ℕ} (bits other : Mask b)
  → bitValue bits ≡ bitValue other → bits ≡ other
bitValue-injective {b} bits other p = sym (bitsOf-value b bits)
  ∙ cong (bitsOf b) p ∙ bitsOf-value b other

empty-value : (b : ℕ) → bitValue (emptyMask b) ≡ zero
empty-value zero = refl
empty-value (suc b) = cong doubleℕ (empty-value b)

empty-count : (b : ℕ) → numberTrue (emptyMask b) ≡ zero
empty-count zero = refl
empty-count (suc b) = empty-count b

-- This extends MayBinaryWeight's doubling law to the odd binary digit.
popcount-odd-double : (n : ℕ)
  → Weight.popcount (suc (doubleℕ n)) ≡ suc (Weight.popcount n)
popcount-odd-double n =
  cong Weight.popcount
    (cong (λ k → suc (doubleℕ k)) (sym (Binary.ℕ→Binℕ→ℕ n)))
  ∙ Weight.popcount-decoding (Binary.binℕpos (Binary.x1 (Binary.ℕ→Binℕ n)))

popcount-value : {b : ℕ} (bits : Mask b)
  → Weight.popcount (bitValue bits) ≡ numberTrue bits
popcount-value {zero} tt = refl
popcount-value {suc b} (false , rest) =
  Weight.popcount-double (bitValue rest) ∙ popcount-value rest
popcount-value {suc b} (true , rest) =
  popcount-odd-double (bitValue rest) ∙ cong suc (popcount-value rest)

singleton : {b : ℕ} → FinData.Fin b → Mask b
singleton {suc b} FinData.zero = true , emptyMask b
singleton {suc b} (FinData.suc i) = false , singleton i

singleton-value : {b : ℕ} (i : FinData.Fin b)
  → bitValue (singleton i) ≡ CF.twoPower (FinData.toℕ i)
singleton-value {suc b} FinData.zero = cong (λ k → suc (doubleℕ k)) (empty-value b)
singleton-value {suc b} (FinData.suc i) = cong doubleℕ (singleton-value i)
  ∙ Weight.double-as-add (CF.twoPower (FinData.toℕ i))

singleton-count : {b : ℕ} (i : FinData.Fin b)
  → numberTrue (singleton i) ≡ 1
singleton-count {suc b} FinData.zero = cong suc (empty-count b)
singleton-count {suc b} (FinData.suc i) = singleton-count i

-- The exact range is proved with the pinned library's ordinary Nat order.
double-monotone : {m n : ℕ} → m ≤ n → doubleℕ m ≤ doubleℕ n
double-monotone {m} (difference , p) = doubleℕ difference ,
  sym (Weight.double-add difference m) ∙ cong doubleℕ p

with-bit-below-double : (digit : Bool) {m n : ℕ}
  → m < n → Lucas.with-bit digit m < doubleℕ n
with-bit-below-double false p = ≤-trans (≤-suc ≤-refl) (double-monotone p)
with-bit-below-double true p = double-monotone p

bitValue-bound : (b : ℕ) (bits : Mask b) → bitValue bits < CF.twoPower b
bitValue-bound zero tt = ≤-refl
bitValue-bound (suc b) (digit , rest) =
  subst (Lucas.with-bit digit (bitValue rest) <_)
    (Weight.double-as-add (CF.twoPower b))
    (with-bit-below-double digit (bitValue-bound b rest))

half-below-double : (m n : ℕ) → m < doubleℕ n → half m < n
half-below-double m zero p = Empty.rec (¬-<-zero p)
half-below-double zero (suc n) p = zero-<suc
half-below-double (suc zero) (suc n) p = zero-<suc
half-below-double (suc (suc m)) (suc n) p =
  suc-≤-suc (half-below-double m n (pred-≤-pred (pred-≤-pred p)))

with-bit-suc : (digit : Bool) (n : ℕ)
  → Lucas.with-bit digit (suc n) ≡ suc (suc (Lucas.with-bit digit n))
with-bit-suc false n = refl
with-bit-suc true n = refl

recombine : (n : ℕ) → Lucas.with-bit (odd n) (half n) ≡ n
recombine zero = refl
recombine (suc zero) = refl
recombine (suc (suc n)) = with-bit-suc (odd n) (half n)
  ∙ cong (λ k → suc (suc k)) (recombine n)

value-bitsOf : (b n : ℕ) → n < CF.twoPower b → bitValue (bitsOf b n) ≡ n
value-bitsOf zero n p = sym (≤0→≡0 (pred-≤-pred p))
value-bitsOf (suc b) n p = cong (Lucas.with-bit (odd n))
    (value-bitsOf b (half n)
      (half-below-double n (CF.twoPower b)
        (subst (n <_) (sym (Weight.double-as-add (CF.twoPower b))) p)))
  ∙ recombine n

boundedEquivalence : (b : ℕ) → Mask b ≃ (Σ[ n ∈ ℕ ] n < CF.twoPower b)
boundedEquivalence b = isoToEquiv (iso
  (λ bits → bitValue bits , bitValue-bound b bits)
  (λ bounded → bitsOf b (bounded .fst))
  (λ bounded → Σ≡Prop (λ _ → isProp≤) (value-bitsOf b (bounded .fst) (bounded .snd)))
  (bitsOf-value b))

-- Literal sums of the chosen distinct powers of two.  The shift parameter
-- is an actual exponent, and no multiplicity is hidden in the definition.
sumPowersFrom : {b : ℕ} → ℕ → Mask b → ℕ
sumPowersFrom {zero} shift tt = zero
sumPowersFrom {suc b} shift (false , rest) = sumPowersFrom (suc shift) rest
sumPowersFrom {suc b} shift (true , rest) =
  CF.twoPower shift + sumPowersFrom (suc shift) rest

sumPowers-shift : {b : ℕ} (shift : ℕ) (bits : Mask b)
  → sumPowersFrom (suc shift) bits ≡ doubleℕ (sumPowersFrom shift bits)
sumPowers-shift {zero} shift tt = refl
sumPowers-shift {suc b} shift (false , rest) = sumPowers-shift (suc shift) rest
sumPowers-shift {suc b} shift (true , rest) =
  cong₂ _+_ (sym (Weight.double-as-add (CF.twoPower shift)))
    (sumPowers-shift (suc shift) rest)
  ∙ sym (Weight.double-add (CF.twoPower shift) (sumPowersFrom (suc shift) rest))

sumPowers : {b : ℕ} → Mask b → ℕ
sumPowers = sumPowersFrom zero

sumPowers-value : {b : ℕ} (bits : Mask b) → sumPowers bits ≡ bitValue bits
sumPowers-value {zero} tt = refl
sumPowers-value {suc b} (false , rest) = sumPowers-shift zero rest
  ∙ cong doubleℕ (sumPowers-value rest)
sumPowers-value {suc b} (true , rest) = cong suc
  (sumPowers-shift zero rest ∙ cong doubleℕ (sumPowers-value rest))

sumPowers-injective : {b : ℕ} (bits other : Mask b)
  → sumPowers bits ≡ sumPowers other → bits ≡ other
sumPowers-injective bits other p = bitValue-injective bits other
  (sym (sumPowers-value bits) ∙ p ∙ sumPowers-value other)
