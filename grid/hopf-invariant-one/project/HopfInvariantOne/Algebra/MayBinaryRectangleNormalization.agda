{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayBinaryRectangleNormalization where

-- The actual tensor-slot erasure predicate agrees exactly with the
-- actual exterior-mask emptiness predicate under rectangular encoding.
-- Consequently the previously proved rectangle equivalence preserves
-- normalization, using the original counit kernels on the Milnor side.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool; false; true; not; _and_)
open import Cubical.Data.Bool.Properties
  using (false≢true; true≢false; and-identityʳ)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rectangle
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MayMonomialReconstruction as Reconstruction
import HopfInvariantOne.Algebra.MilnorSelection as Selection
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as Normal
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.SquarefreeRectangles as Squarefree

private
  bool-from-true : (a b : Bool) → (a ≡ true → b ≡ true)
    → (b ≡ true → a ≡ true) → a ≡ b
  bool-from-true false false forward backward = refl
  bool-from-true false true forward backward = Empty.rec (false≢true (backward refl))
  bool-from-true true false forward backward = Empty.rec (false≢true (forward refl))
  bool-from-true true true forward backward = refl

  not-true-to-false : (b : Bool) → not b ≡ true → b ≡ false
  not-true-to-false false p = refl
  not-true-to-false true p = Empty.rec (false≢true p)

isZero : ℕ → Bool
isZero zero = true
isZero (suc n) = false

isZero-sound : (n : ℕ) → isZero n ≡ true → n ≡ zero
isZero-sound zero p = refl
isZero-sound (suc n) p = Empty.rec (false≢true p)

isZero-bitValue : (b : ℕ) (mask : Bits.Mask b)
  → isZero (Bits.bitValue mask) ≡ Product.isEmpty b mask
isZero-bitValue b mask = bool-from-true _ _ forward backward
  where
  forward : isZero (Bits.bitValue mask) ≡ true → Product.isEmpty b mask ≡ true
  forward zero-value = cong (Product.isEmpty b)
      (Bits.bitValue-injective mask (Bits.emptyMask b)
        (isZero-sound (Bits.bitValue mask) zero-value ∙ sym (Bits.empty-value b)))
    ∙ Squarefree.empty-isEmpty b
  backward : Product.isEmpty b mask ≡ true → isZero (Bits.bitValue mask) ≡ true
  backward empty = cong isZero
    (cong Bits.bitValue (Product.empty-characterization b mask empty) ∙ Bits.empty-value b)

allFin-single : (n : ℕ) (target : F.Fin n) (value : Bool) (f : F.Fin n → Bool)
  → f target ≡ value → ((other : F.Fin n) → ¬ (other ≡ target) → f other ≡ true)
  → Normal.allFin n f ≡ value
allFin-single (suc n) F.zero value f at away = cong₂ _and_ at
    (Normal.all-complete n (λ i → f (F.suc i)) (λ i → away (F.suc i) FP.snotz))
  ∙ and-identityʳ value
allFin-single (suc n) (F.suc target) value f at away = cong₂ _and_
  (away F.zero FP.znots)
  (allFin-single n target value (λ i → f (F.suc i)) at
    (λ i different → away (F.suc i) (λ equal → different (FP.injSucFin equal))))

survives-self : {n : ℕ} (slot : F.Fin (suc n)) → Selection.survives slot slot ≡ false
survives-self F.zero = refl
survives-self {suc n} (F.suc slot) = survives-self slot

survives-other : {n : ℕ} (slot other : F.Fin (suc n)) → ¬ (slot ≡ other)
  → Selection.survives slot other ≡ true
survives-other F.zero F.zero different = Empty.rec (different refl)
survives-other F.zero (F.suc other) different = refl
survives-other (F.suc slot) F.zero different = refl
survives-other {suc n} (F.suc slot) (F.suc other) different =
  survives-other slot other (λ equal → different (cong F.suc equal))

emptySlot-unit : (n : ℕ) (slot : F.Fin n) → Normal.emptySlot n slot FCM.ε ≡ true
emptySlot-unit zero ()
emptySlot-unit (suc n) slot = refl

emptySlot-product : (n : ℕ) (slot : F.Fin n) (m l : Normal.At.P.Monomial n)
  → Normal.emptySlot n slot (m FCM.· l)
    ≡ Normal.emptySlot n slot m and Normal.emptySlot n slot l
emptySlot-product zero ()
emptySlot-product (suc n) slot m l = refl

emptySlot-generator-self : (n : ℕ) (slot : F.Fin n) (j : ℕ)
  → Normal.emptySlot n slot FCM.⟦ slot , j ⟧ ≡ false
emptySlot-generator-self zero ()
emptySlot-generator-self (suc n) slot j = survives-self slot

emptySlot-generator-other : (n : ℕ) (slot other : F.Fin n) (j : ℕ)
  → ¬ (slot ≡ other) → Normal.emptySlot n slot FCM.⟦ other , j ⟧ ≡ true
emptySlot-generator-other zero ()
emptySlot-generator-other (suc n) slot other j different = survives-other slot other different

module Construction (arity generators bits : ℕ) where
  module R = Rectangle.Construction arity generators bits
  module W = Weight.Construction arity
  module M = Reconstruction.Construction arity
  module Pack = Squarefree.Rectangle generators bits
  open W.M using (Monomial; power)
  open R using (Rows; encode; encodeRow)

  emptySlot-productFin : (slot : F.Fin arity) (n : ℕ) (f : F.Fin n → Monomial)
    → Normal.emptySlot arity slot (M.productFin n f)
      ≡ Normal.allFin n (λ i → Normal.emptySlot arity slot (f i))
  emptySlot-productFin slot zero f = emptySlot-unit arity slot
  emptySlot-productFin slot (suc n) f =
    emptySlot-product arity slot (f F.zero) (M.productFin n (λ i → f (F.suc i)))
    ∙ cong (Normal.emptySlot arity slot (f F.zero) and_)
      (emptySlot-productFin slot n (λ i → f (F.suc i)))

  emptySlot-power-self : (slot : F.Fin arity) (j exponent : ℕ)
    → Normal.emptySlot arity slot (power FCM.⟦ slot , j ⟧ exponent) ≡ isZero exponent
  emptySlot-power-self slot j zero = emptySlot-unit arity slot
  emptySlot-power-self slot j (suc exponent) =
    emptySlot-product arity slot FCM.⟦ slot , j ⟧ (power FCM.⟦ slot , j ⟧ exponent)
    ∙ cong (_and Normal.emptySlot arity slot (power FCM.⟦ slot , j ⟧ exponent))
      (emptySlot-generator-self arity slot j)

  emptySlot-power-other : (slot other : F.Fin arity) (j exponent : ℕ)
    → ¬ (slot ≡ other)
    → Normal.emptySlot arity slot (power FCM.⟦ other , j ⟧ exponent) ≡ true
  emptySlot-power-other slot other j zero different = emptySlot-unit arity slot
  emptySlot-power-other slot other j (suc exponent) different =
    emptySlot-product arity slot FCM.⟦ other , j ⟧ (power FCM.⟦ other , j ⟧ exponent)
    ∙ cong₂ _and_ (emptySlot-generator-other arity slot other j different)
      (emptySlot-power-other slot other j exponent different)

  emptySlot-row-self : (slot : F.Fin arity) (row : Pack.Rows)
    → Normal.emptySlot arity slot (encodeRow slot row)
      ≡ Normal.allFin generators (λ i → Product.isEmpty bits (row i))
  emptySlot-row-self slot row = emptySlot-productFin slot generators
      (λ i → power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i)))
    ∙ cong (Normal.allFin generators) (funExt (λ i →
      emptySlot-power-self slot (F.toℕ i) (Bits.bitValue (row i)) ∙ isZero-bitValue bits (row i)))

  emptySlot-row-other : (slot other : F.Fin arity) (row : Pack.Rows)
    → ¬ (slot ≡ other) → Normal.emptySlot arity slot (encodeRow other row) ≡ true
  emptySlot-row-other slot other row different = emptySlot-productFin slot generators
      (λ i → power FCM.⟦ other , F.toℕ i ⟧ (Bits.bitValue (row i)))
    ∙ Normal.all-complete generators
      (λ i → Normal.emptySlot arity slot (power FCM.⟦ other , F.toℕ i ⟧ (Bits.bitValue (row i))))
      (λ i → emptySlot-power-other slot other (F.toℕ i) (Bits.bitValue (row i)) different)

  packed-emptiness : (row : Pack.Rows)
    → Normal.allFin generators (λ i → Product.isEmpty bits (row i))
      ≡ Product.isEmpty (generators · bits) (Pack.pack row)
  packed-emptiness row = bool-from-true _ _ forward backward
    where
    forward : Normal.allFin generators (λ i → Product.isEmpty bits (row i)) ≡ true
      → Product.isEmpty (generators · bits) (Pack.pack row) ≡ true
    forward all-empty = cong (Product.isEmpty (generators · bits))
        (Pack.rows-empty→pack-empty row (λ i → Product.empty-characterization bits (row i)
          (Normal.all-sound generators (λ j → Product.isEmpty bits (row j)) all-empty i)))
      ∙ Squarefree.empty-isEmpty (generators · bits)
    backward : Product.isEmpty (generators · bits) (Pack.pack row) ≡ true
      → Normal.allFin generators (λ i → Product.isEmpty bits (row i)) ≡ true
    backward empty = Normal.all-complete generators (λ i → Product.isEmpty bits (row i))
      (λ i → cong (Product.isEmpty bits)
        (Pack.pack-empty→rows-empty row
          (Product.empty-characterization (generators · bits) (Pack.pack row) empty) i)
        ∙ Squarefree.empty-isEmpty bits)

  emptySlot-encoded : (rows : Rows) (slot : F.Fin arity)
    → Normal.emptySlot arity slot (encode rows)
      ≡ Product.isEmpty (generators · bits) (Pack.pack (rows slot))
  emptySlot-encoded rows slot = emptySlot-productFin slot arity (λ other → encodeRow other (rows other))
    ∙ allFin-single arity slot (Normal.allFin generators (λ i → Product.isEmpty bits (rows slot i)))
      (λ other → Normal.emptySlot arity slot (encodeRow other (rows other)))
      (emptySlot-row-self slot (rows slot))
      (λ other different → emptySlot-row-other slot other (rows other) (λ equal → different (sym equal)))
    ∙ packed-emptiness (rows slot)

  packedNormal : Rows → Bool
  packedNormal rows = Normal.allFin arity
    (λ slot → not (Product.isEmpty (generators · bits) (Pack.pack (rows slot))))

  normal-encoded : (rows : Rows) → Normal.normalMonomial arity (encode rows) ≡ packedNormal rows
  normal-encoded rows = cong (Normal.allFin arity)
    (funExt (λ slot → cong not (emptySlot-encoded rows slot)))

  packed-nonempty-to-normalized : (rows : Rows)
    → ((slot : F.Fin arity) → Product.isEmpty (generators · bits) (Pack.pack (rows slot)) ≡ false)
    → MN.Normalized arity (Normal.At.P.monomial-value arity (encode rows))
  packed-nonempty-to-normalized rows nonempty = Normal.monomial-normal arity (encode rows)
    (Normal.all-complete arity (λ slot → Normal.occupied arity slot (encode rows))
      (λ slot → cong not (emptySlot-encoded rows slot ∙ nonempty slot)))

  normalized-to-packed-nonempty : (rows : Rows)
    → MN.Normalized arity (Normal.At.P.monomial-value arity (encode rows))
    → (slot : F.Fin arity) → Product.isEmpty (generators · bits) (Pack.pack (rows slot)) ≡ false
  normalized-to-packed-nonempty rows normal slot = sym (emptySlot-encoded rows slot)
    ∙ not-true-to-false (Normal.emptySlot arity slot (encode rows))
      (Normal.all-sound arity (λ other → Normal.occupied arity other (encode rows))
        (Normal.normal-monomial arity (encode rows) normal) slot)
