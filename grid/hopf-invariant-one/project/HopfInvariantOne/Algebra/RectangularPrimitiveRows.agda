{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularPrimitiveRows where

-- In an actually split tensor slot, the leading coproduct of all bits
-- of one Milnor generator is the sum over its disjoint partitions. The
-- two summands are the literal monomial evaluations of the two encoded
-- binary exponents. Unsplit slots have their literal single-slot value.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayFilteredMap as Filtered
import HopfInvariantOne.Algebra.MayLeadingProduct as Leading
import HopfInvariantOne.Algebra.MayBinaryFactorization as Factorization
import HopfInvariantOne.Algebra.MayPrimitiveCofaces as Primitive
import HopfInvariantOne.Algebra.RectangularBinaryFactors as Rectangle
import HopfInvariantOne.Algebra.SquarefreePartitionExpansion as Expansion

offset : (shift : ℕ) {size : ℕ} → Fin.Fin size → ℕ
offset shift Fin.zero = shift
offset shift (Fin.suc i) = offset (suc shift) i

module Construction (q g b : ℕ) (position : Fin.Fin (suc (suc q))) where
  module M = Rectangle.Construction q g b
  module C = Primitive.Coface q position
  module T = Filtration.Construction (suc q)
  module E = Expansion.Construction T.Ring
  private
    module R = T.R
    module B = Factorization.Construction (suc q)
    module P = Primitive.Target (suc q)

  binary : (slot : Fin.Fin (suc q)) (j k : ℕ) → T.Ring .fst
  binary slot j k = T.P.monomial-value (B.factorMonomial ((slot , j) , k))

  imageValue : MC.SlotImage (Fin.Fin (suc q)) → (j k : ℕ) → T.Ring .fst
  imageValue (MC.singleSlot slot) j k = binary slot j k
  imageValue (MC.splitSlot l r) j k = R._+_ (binary l j k) (binary r j k)

  private
    binary-agrees : (slot : Fin.Fin (suc q)) (j k : ℕ)
      → P.binary slot j k .fst ≡ binary slot j k
    binary-agrees slot j k = sym (Filtered.Evaluation.monomial-frobenius (suc q) FCM.⟦ slot , j ⟧ k)

    image-agrees : (image : MC.SlotImage (Fin.Fin (suc q))) (j k : ℕ)
      → Leading.LeadingData.leading (P.primitiveImage image j k) .fst ≡ imageValue image j k
    image-agrees (MC.singleSlot slot) j k = binary-agrees slot j k
    image-agrees (MC.splitSlot l r) j k = cong₂ R._+_ (binary-agrees l j k) (binary-agrees r j k)

  primitive-bits : (s : Fin.Fin q) (j size shift : ℕ) (bits : Bits.Mask size)
    → C.Words.primitiveWord (M.bitFactors (s , j) size shift bits)
      ≡ E.paint size (λ i → imageValue (Full.placement position s) j (offset shift i)) bits
  primitive-bits s j zero shift tt = refl
  primitive-bits s j (suc size) shift (false , bits) = primitive-bits s j size (suc shift) bits
  primitive-bits s j (suc size) shift (true , bits) = cong₂ R._·_
    (image-agrees (Full.placement position s) j shift) (primitive-bits s j size (suc shift) bits)

  encodedBits : (slot : Fin.Fin (suc q)) (j shift size : ℕ) → Bits.Mask size → T.Ring .fst
  encodedBits slot j shift size bits =
    T.P.monomial-value (T.W.M.power FCM.⟦ slot , j ⟧ (Bits.sumPowersFrom shift bits))

  paint-binary : (slot : Fin.Fin (suc q)) (j size shift : ℕ) (bits : Bits.Mask size)
    → E.paint size (λ i → binary slot j (offset shift i)) bits ≡ encodedBits slot j shift size bits
  paint-binary slot j zero shift tt = refl
  paint-binary slot j (suc size) shift (false , bits) = paint-binary slot j size (suc shift) bits
  paint-binary slot j (suc size) shift (true , bits) =
    cong (R._·_ (binary slot j shift)) (paint-binary slot j size (suc shift) bits)
    ∙ cong T.P.monomial-value (B.power-add FCM.⟦ slot , j ⟧ (CF.twoPower shift) (Bits.sumPowersFrom (suc shift) bits))

  on-single : (s : Fin.Fin q) (t : Fin.Fin (suc q)) (j size shift : ℕ) (bits : Bits.Mask size)
    → Full.placement position s ≡ MC.singleSlot t
    → C.Words.primitiveWord (M.bitFactors (s , j) size shift bits) ≡ encodedBits t j shift size bits
  on-single s t j size shift bits placement = primitive-bits s j size shift bits
    ∙ cong (λ im → E.paint size (λ i → imageValue im j (offset shift i)) bits) placement
    ∙ paint-binary t j size shift bits

  on-split : (s : Fin.Fin q) (l r : Fin.Fin (suc q)) (j size shift : ℕ) (bits : Bits.Mask size)
    → Full.placement position s ≡ MC.splitSlot l r
    → C.Words.primitiveWord (M.bitFactors (s , j) size shift bits)
      ≡ E.partitionSum size bits (λ a b → R._·_ (encodedBits l j shift size a) (encodedBits r j shift size b))
  on-split s l r j size shift bits placement = primitive-bits s j size shift bits
    ∙ cong (λ im → E.paint size (λ i → imageValue im j (offset shift i)) bits) placement
    ∙ E.expansion size bits (λ i → binary l j (offset shift i)) (λ i → binary r j (offset shift i))
    ∙ E.sum-cong size bits _ _ (λ a b → cong₂ R._·_ (paint-binary l j size shift a) (paint-binary r j size shift b))

  encodedValue : (slot : Fin.Fin (suc q)) (j size : ℕ) → Bits.Mask size → T.Ring .fst
  encodedValue slot j size bits = T.P.monomial-value (T.W.M.power FCM.⟦ slot , j ⟧ (Bits.bitValue bits))

  zero-offset : (slot : Fin.Fin (suc q)) (j size : ℕ) (bits : Bits.Mask size)
    → encodedBits slot j 0 size bits ≡ encodedValue slot j size bits
  zero-offset slot j size bits = cong (λ exp → T.P.monomial-value (T.W.M.power FCM.⟦ slot , j ⟧ exp))
    (Bits.sumPowers-value bits)

  row-split : (s : Fin.Fin q) (l r : Fin.Fin (suc q)) (j size : ℕ) (bits : Bits.Mask size)
    → Full.placement position s ≡ MC.splitSlot l r
    → C.Words.primitiveWord (M.bitFactors (s , j) size 0 bits)
      ≡ E.partitionSum size bits (λ a b → R._·_ (encodedValue l j size a) (encodedValue r j size b))
  row-split s l r j size bits placement = on-split s l r j size 0 bits placement
    ∙ E.sum-cong size bits _ _ (λ a b → cong₂ R._·_ (zero-offset l j size a) (zero-offset r j size b))
