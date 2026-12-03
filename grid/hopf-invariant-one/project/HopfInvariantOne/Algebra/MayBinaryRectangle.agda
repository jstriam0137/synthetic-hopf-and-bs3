{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayBinaryRectangle where

-- Finite rectangular subsets of the actual Milnor binary factors.
-- The tensor slot, Milnor generator, and Frobenius bit are separate
-- indices.  Encoding lands in the actual FreeComMonoid of tensor
-- variables, with its actual multiplicity and May-weight functions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order
  using (_≤_; _<_; ≤-refl; ≤-sucℕ; ≤-trans; ≤SumLeft; ≤SumRight;
    <≤-trans; <-irrefl; splitℕ-<; isProp≤)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.MayBinaryWeight as Binary
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MayMonomialReconstruction as Reconstruction
import HopfInvariantOne.Algebra.MonomialMultiplicity as Multiplicity

Rect : (arity generators bits : ℕ) → Type₀
Rect arity generators bits = F.Fin arity → F.Fin generators → Bits.Mask bits

sumFin-snoc : (n : ℕ) (f : F.Fin (suc n) → ℕ)
  → Weight.sumFin (suc n) f
    ≡ Weight.sumFin n (λ i → f (F.weakenFin i)) + f (F.fromℕ n)
sumFin-snoc zero f = Nat.+-zero (f F.zero)
sumFin-snoc (suc n) f = cong (f F.zero +_)
    (sumFin-snoc n (λ i → f (F.suc i)))
  ∙ Nat.+-assoc (f F.zero)
      (Weight.sumFin n (λ i → f (F.suc (F.weakenFin i))))
      (f (F.suc (F.fromℕ n)))

sumFin-interchange : (n m : ℕ) (f : F.Fin n → F.Fin m → ℕ)
  → Weight.sumFin n (λ i → Weight.sumFin m (f i))
    ≡ Weight.sumFin m (λ j → Weight.sumFin n (λ i → f i j))
sumFin-interchange zero m f = sym (Weight.sumFin-zero m (λ _ → zero) (λ _ → refl))
sumFin-interchange (suc n) m f =
  cong (Weight.sumFin m (f F.zero) +_)
    (sumFin-interchange n m (λ i → f (F.suc i)))
  ∙ sym (Weight.sumFin-additive m (f F.zero)
      (λ j → Weight.sumFin n (λ i → f (F.suc i) j)))

module Construction (arity generators bits : ℕ) where
  module W = Weight.Construction arity
  module R = Reconstruction.Construction arity
  module Ext = Multiplicity.Construction W.Variable W.variable-discrete
  open W using (Variable; generatorCost; cost; supportBound; slotWeight; finiteWeight; weight)
  open W.M using (Monomial; multiplicity; power; contribution)

  Rows : Type₀
  Rows = Rect arity generators bits

  encodeRow : (slot : F.Fin arity) → (F.Fin generators → Bits.Mask bits) → Monomial
  encodeRow slot row = R.productFin generators
    (λ i → power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i)))

  encode : Rows → Monomial
  encode rows = R.productFin arity (λ slot → encodeRow slot (rows slot))

  row-multiplicity : (slot : F.Fin arity) (row : F.Fin generators → Bits.Mask bits)
    (i : F.Fin generators)
    → multiplicity (slot , F.toℕ i) (encodeRow slot row) ≡ Bits.bitValue (row i)
  row-multiplicity slot row i = R.multiplicity-productFin (slot , F.toℕ i) generators
      (λ j → power FCM.⟦ slot , F.toℕ j ⟧ (Bits.bitValue (row j)))
    ∙ Weight.sumFin-single generators i (Bits.bitValue (row i))
      (λ j → multiplicity (slot , F.toℕ i)
        (power FCM.⟦ slot , F.toℕ j ⟧ (Bits.bitValue (row j))))
      (W.M.generator-power-self (slot , F.toℕ i) (Bits.bitValue (row i)))
      (λ j different → W.M.generator-power-other (slot , F.toℕ i) (slot , F.toℕ j)
        (λ equal → different (FP.inj-toℕ (sym (cong snd equal)))) (Bits.bitValue (row j)))

  row-other-slot : (v : Variable) (slot : F.Fin arity)
    (row : F.Fin generators → Bits.Mask bits) → ¬ (v .fst ≡ slot)
    → multiplicity v (encodeRow slot row) ≡ zero
  row-other-slot v slot row different = R.multiplicity-productFin v generators
      (λ i → power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i)))
    ∙ Weight.sumFin-zero generators
      (λ i → multiplicity v (power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i))))
      (λ i → W.M.generator-power-other v (slot , F.toℕ i)
        (λ equal → different (cong fst equal)) (Bits.bitValue (row i)))

  multiplicity-in-range : (rows : Rows) (slot : F.Fin arity) (i : F.Fin generators)
    → multiplicity (slot , F.toℕ i) (encode rows) ≡ Bits.bitValue (rows slot i)
  multiplicity-in-range rows slot i = R.multiplicity-productFin (slot , F.toℕ i) arity
      (λ other → encodeRow other (rows other))
    ∙ Weight.sumFin-single arity slot (Bits.bitValue (rows slot i))
      (λ other → multiplicity (slot , F.toℕ i) (encodeRow other (rows other)))
      (row-multiplicity slot (rows slot) i)
      (λ other different → row-other-slot (slot , F.toℕ i) other (rows other)
        (λ equal → different (sym equal)))

  row-above : (v : Variable) (slot : F.Fin arity)
    (row : F.Fin generators → Bits.Mask bits) → generators ≤ v .snd
    → multiplicity v (encodeRow slot row) ≡ zero
  row-above v slot row above = R.multiplicity-productFin v generators
      (λ i → power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i)))
    ∙ Weight.sumFin-zero generators
      (λ i → multiplicity v (power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i))))
      (λ i → W.M.generator-power-other v (slot , F.toℕ i)
        (λ equal → <-irrefl (<≤-trans
          (subst (_< generators) (sym (cong snd equal)) (FP.toℕ<n i)) above))
        (Bits.bitValue (row i)))

  multiplicity-above : (rows : Rows) (v : Variable) → generators ≤ v .snd
    → multiplicity v (encode rows) ≡ zero
  multiplicity-above rows v above =
    R.multiplicity-productFin v arity (λ slot → encodeRow slot (rows slot))
    ∙ Weight.sumFin-zero arity (λ slot → multiplicity v (encodeRow slot (rows slot)))
      (λ slot → row-above v slot (rows slot) above)

  -- The generator bound is stated by actual vanishing multiplicities,
  -- not by the deliberately generous supportBound used to define weight.
  GeneratorBound : Monomial → Type₀
  GeneratorBound m = (v : Variable) → generators ≤ v .snd → multiplicity v m ≡ zero

  ExponentBound : Monomial → Type₀
  ExponentBound m = (slot : F.Fin arity) (i : F.Fin generators)
    → multiplicity (slot , F.toℕ i) m < CF.twoPower bits

  Bounded : Monomial → Type₀
  Bounded m = GeneratorBound m × ExponentBound m

  bounded-is-prop : (m : Monomial) → isProp (Bounded m)
  bounded-is-prop m = isProp×
    (isPropΠ (λ v → isPropΠ (λ _ → Nat.isSetℕ _ _)))
    (isPropΠ (λ _ → isPropΠ (λ _ → isProp≤)))

  encode-bounded : (rows : Rows) → Bounded (encode rows)
  encode-bounded rows .fst = multiplicity-above rows
  encode-bounded rows .snd slot i =
    subst (_< CF.twoPower bits) (sym (multiplicity-in-range rows slot i))
      (Bits.bitValue-bound bits (rows slot i))

  decode : Monomial → Rows
  decode m slot i = Bits.bitsOf bits (multiplicity (slot , F.toℕ i) m)

  decode-encode : (rows : Rows) → decode (encode rows) ≡ rows
  decode-encode rows = funExt (λ slot → funExt (λ i →
    cong (Bits.bitsOf bits) (multiplicity-in-range rows slot i)
    ∙ Bits.bitsOf-value bits (rows slot i)))

  encode-injective : (rows other : Rows) → encode rows ≡ encode other → rows ≡ other
  encode-injective rows other p = sym (decode-encode rows)
    ∙ cong decode p ∙ decode-encode other

  encode-decode : (m : Monomial) → Bounded m → encode (decode m) ≡ m
  encode-decode m bounded = Ext.multiplicity-extensional (encode (decode m)) m
    (λ v → cases v (splitℕ-< (v .snd) generators))
    where
    cases : (v : Variable) → (v .snd < generators) ⊎ (generators ≤ v .snd)
      → multiplicity v (encode (decode m)) ≡ multiplicity v m
    cases (slot , j) (inl below) =
      cong (λ k → multiplicity (slot , k) (encode (decode m))) (sym index-value)
      ∙ multiplicity-in-range (decode m) slot index
      ∙ Bits.value-bitsOf bits (multiplicity (slot , F.toℕ index) m) (bounded .snd slot index)
      ∙ cong (λ k → multiplicity (slot , k) m) index-value
      where
      index = FP.fromℕ' generators j below
      index-value = FP.toFromId' generators j below
    cases v (inr above) = multiplicity-above (decode m) v above
      ∙ sym (bounded .fst v above)

  bounded-equivalence : Rows ≃ (Σ[ m ∈ Monomial ] Bounded m)
  bounded-equivalence = isoToEquiv (iso
    (λ rows → encode rows , encode-bounded rows)
    (λ bounded → decode (bounded .fst))
    (λ bounded → Σ≡Prop bounded-is-prop (encode-decode (bounded .fst) (bounded .snd)))
    decode-encode)

  -- Exact weight, including the passage from the global monomial cutoff
  -- to this smaller generator cutoff.  This passage uses proved zero
  -- multiplicities and does not claim supportBound(encode rows) ≤ generators.
  slotWeight-outside : (m : Monomial) → GeneratorBound m
    → (j : ℕ) → generators ≤ j → slotWeight j m ≡ zero
  slotWeight-outside m bounded j above = Weight.sumFin-zero arity
    (λ slot → contribution (slot , j) m)
    (λ slot → cong (λ e → generatorCost j · Binary.popcount e) (bounded (slot , j) above)
      ∙ sym (Nat.0≡m·0 (generatorCost j)))

  finiteWeight-extension : (m : Monomial) → GeneratorBound m → (extra : ℕ)
    → finiteWeight (extra + generators) m ≡ finiteWeight generators m
  finiteWeight-extension m bounded zero = refl
  finiteWeight-extension m bounded (suc extra) = cong₂ _+_
    (slotWeight-outside m bounded (extra + generators) ≤SumRight)
    (finiteWeight-extension m bounded extra)

  finiteWeight-at-bound : (m : Monomial) → GeneratorBound m
    → finiteWeight generators m ≡ weight m
  finiteWeight-at-bound m bounded = sym (finiteWeight-extension m bounded (supportBound m))
    ∙ W.weight-at-bound m (supportBound m + generators) ≤SumLeft

  finiteWeight-as-sum : (bound : ℕ) (m : Monomial)
    → finiteWeight bound m ≡ Weight.sumFin bound (λ i → slotWeight (F.toℕ i) m)
  finiteWeight-as-sum zero m = refl
  finiteWeight-as-sum (suc bound) m = cong (slotWeight bound m +_) (finiteWeight-as-sum bound m)
    ∙ Nat.+-comm (slotWeight bound m) (Weight.sumFin bound (λ i → slotWeight (F.toℕ i) m))
    ∙ cong₂ _+_
      (Weight.sumFin-cong bound (λ i → slotWeight (F.toℕ i) m)
        (λ i → slotWeight (F.toℕ (F.weakenFin i)) m)
        (λ i → cong (λ j → slotWeight j m) (sym (FP.weakenRespToℕ i))))
      (cong (λ j → slotWeight j m) (sym (F.toFromId bound)))
    ∙ sym (sumFin-snoc bound (λ i → slotWeight (F.toℕ i) m))

  rowWeight : Rows → ℕ
  rowWeight rows = Weight.sumFin arity (λ slot → Weight.sumFin generators
    (λ i → generatorCost (F.toℕ i) · Bits.numberTrue (rows slot i)))

  weight-exact : (rows : Rows) → weight (encode rows) ≡ rowWeight rows
  weight-exact rows = sym (finiteWeight-at-bound (encode rows) (multiplicity-above rows))
    ∙ finiteWeight-as-sum generators (encode rows)
    ∙ Weight.sumFin-cong generators
      (λ i → slotWeight (F.toℕ i) (encode rows))
      (λ i → Weight.sumFin arity
        (λ slot → generatorCost (F.toℕ i) · Bits.numberTrue (rows slot i)))
      (λ i → Weight.sumFin-cong arity
        (λ slot → contribution (slot , F.toℕ i) (encode rows))
        (λ slot → generatorCost (F.toℕ i) · Bits.numberTrue (rows slot i))
        (λ slot → cong (generatorCost (F.toℕ i) ·_)
          (cong Binary.popcount (multiplicity-in-range rows slot i)
            ∙ Bits.popcount-value (rows slot i))))
    ∙ sumFin-interchange generators arity
      (λ i slot → generatorCost (F.toℕ i) · Bits.numberTrue (rows slot i))
