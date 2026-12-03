{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularPrimitiveSlots where

-- In a whole tensor slot, not merely one generator, the actual May
-- leading coface is either the literal unchanged encoded slot or the
-- sum of all two-slot partitions. This is uniform in the number of
-- generators and bit positions. It also assembles all tensor slots
-- into the genuine associated-graded coface of a rectangle monomial.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
import Cubical.Data.FinData.Base as Fin
import Cubical.HITs.FreeComMonoids.Base as FCM
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rectangle
import HopfInvariantOne.Algebra.MayAssociatedGraded as Gr
import HopfInvariantOne.Algebra.RectangularPrimitiveRows as BitsCoface
import HopfInvariantOne.Algebra.RectangularPartitionSums as Sums

module Construction (q g b : ℕ) (position : Fin.Fin (suc (suc q))) where
  module C = BitsCoface.Construction q g b position
  module M = C.M
  module T = C.T
  module E = Sums.Construction T.Ring
  module Target = Rectangle.Construction (suc q) g b
  private module R = T.R

  word-append : (xs ys : List M.F.BinaryFactor)
    → C.C.Words.primitiveWord (xs ++ ys) ≡ R._·_ (C.C.Words.primitiveWord xs) (C.C.Words.primitiveWord ys)
  word-append [] ys = sym (R.·IdL (C.C.Words.primitiveWord ys))
  word-append (x ∷ xs) ys = cong (R._·_ _) (word-append xs ys) ∙ R.·Assoc _ _ _

  word-flatten : (size : ℕ) (pieces : Fin.Fin size → List M.F.BinaryFactor)
    → C.C.Words.primitiveWord (M.F.flattenFin size pieces)
      ≡ E.productFin size (λ i → C.C.Words.primitiveWord (pieces i))
  word-flatten zero pieces = refl
  word-flatten (suc size) pieces = word-append (pieces Fin.zero) (M.F.flattenFin size (λ i → pieces (Fin.suc i)))
    ∙ cong (R._·_ (C.C.Words.primitiveWord (pieces Fin.zero))) (word-flatten size (λ i → pieces (Fin.suc i)))

  value-product : (size : ℕ) (f : Fin.Fin size → T.W.M.Monomial)
    → E.productFin size (λ i → T.P.monomial-value (f i)) ≡ T.P.monomial-value (Target.R.productFin size f)
  value-product zero f = refl
  value-product (suc size) f = cong (R._·_ (T.P.monomial-value (f Fin.zero))) (value-product size (λ i → f (Fin.suc i)))

  slotValue : Fin.Fin (suc q) → (Fin.Fin g → Bits.Mask b) → T.Ring .fst
  slotValue slot row = T.P.monomial-value (Target.encodeRow slot row)

  slot-product : (slot : Fin.Fin (suc q)) (row : Fin.Fin g → Bits.Mask b)
    → E.productFin g (λ i → C.encodedValue slot (Fin.toℕ i) b (row i)) ≡ slotValue slot row
  slot-product slot row = value-product g (λ i → T.W.M.power FCM.⟦ slot , Fin.toℕ i ⟧ (Bits.bitValue (row i)))

  on-single : (s : Fin.Fin q) (t : Fin.Fin (suc q)) (row : Fin.Fin g → Bits.Mask b)
    → Full.placement position s ≡ MC.singleSlot t
    → C.C.Words.primitiveWord (M.rowFactors s row) ≡ slotValue t row
  on-single s t row placement = word-flatten g (λ i → M.bitFactors (s , Fin.toℕ i) b zero (row i))
    ∙ E.product-cong g _ _ (λ i → C.on-single s t (Fin.toℕ i) b 0 (row i) placement ∙ C.zero-offset t (Fin.toℕ i) b (row i))
    ∙ slot-product t row

  on-split : (s : Fin.Fin q) (l r : Fin.Fin (suc q)) (row : Fin.Fin g → Bits.Mask b)
    → Full.placement position s ≡ MC.splitSlot l r
    → C.C.Words.primitiveWord (M.rowFactors s row)
      ≡ E.partition g b row (λ as ds → R._·_ (slotValue l as) (slotValue r ds))
  on-split s l r row placement = word-flatten g (λ i → M.bitFactors (s , Fin.toℕ i) b zero (row i))
    ∙ E.product-cong g _ _ (λ i → C.row-split s l r (Fin.toℕ i) b (row i) placement)
    ∙ E.separated-sums g b row (λ i → C.encodedValue l (Fin.toℕ i) b) (λ i → C.encodedValue r (Fin.toℕ i) b)
    ∙ E.congruence g b row _ _ (λ as ds → cong₂ R._·_ (slot-product l as) (slot-product r ds))

  slotImage : MC.SlotImage (Fin.Fin (suc q)) → (Fin.Fin g → Bits.Mask b) → T.Ring .fst
  slotImage (MC.singleSlot t) row = slotValue t row
  slotImage (MC.splitSlot l r) row = E.partition g b row (λ as ds → R._·_ (slotValue l as) (slotValue r ds))

  slot-formula : (s : Fin.Fin q) (row : Fin.Fin g → Bits.Mask b)
    → C.C.Words.primitiveWord (M.rowFactors s row) ≡ slotImage (Full.placement position s) row
  slot-formula s row = cases (Full.placement position s) refl
    where
    cases : (im : MC.SlotImage (Fin.Fin (suc q))) → Full.placement position s ≡ im
      → C.C.Words.primitiveWord (M.rowFactors s row) ≡ slotImage im row
    cases (MC.singleSlot t) p = on-single s t row p
    cases (MC.splitSlot l r) p = on-split s l r row p

  polynomial : M.R.Rows → T.Ring .fst
  polynomial rows = E.productFin q (λ s → slotImage (Full.placement position s) (rows s))

  word-formula : (rows : M.R.Rows) → C.C.Words.primitiveWord (M.factors rows) ≡ polynomial rows
  word-formula rows = word-flatten q (λ s → M.rowFactors s (rows s))
    ∙ E.product-cong q _ _ (λ s → slot-formula s (rows s))

  private
    filtered-value : (bs : List M.F.BinaryFactor)
      → C.C.primitiveWordFiltered bs .fst ≡ C.C.Words.primitiveWord bs
    filtered-value [] = refl
    filtered-value (a ∷ bs) = refl

  filtered : (rows : M.R.Rows) → T.Filtered (M.F.sumCosts (M.factors rows)) .fst
  filtered rows = polynomial rows ,
    (cong (T.Level.discard (M.F.sumCosts (M.factors rows)) .fst)
      (sym (filtered-value (M.factors rows) ∙ word-formula rows)) ∙ C.C.primitiveWordFiltered (M.factors rows) .snd)

  actual-coface : (rows : M.R.Rows)
    → Gr.face (M.F.sumCosts (M.factors rows)) q position .fst
        (Gr.monomialClass q (M.F.sumCosts (M.factors rows)) (M.R.encode rows) (≤-reflexive (M.exact-weight rows)))
      ≡ Gr.Quotient.class (M.F.sumCosts (M.factors rows)) (suc q) (filtered rows)
  actual-coface rows = M.Coface.on-rectangle position rows
    ∙ cong (Gr.Quotient.class (M.F.sumCosts (M.factors rows)) (suc q))
        (kerGroup≡ (T.Level.discard (M.F.sumCosts (M.factors rows)))
          (filtered-value (M.factors rows) ∙ word-formula rows))
