{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularBinaryFactors where

-- A rectangle gives an explicit row-major word of its actual binary
-- Milnor factors. Its product is exactly the rectangle encoding, its
-- cost is exactly the May weight, and each actual associated-graded
-- coface on that encoding is the product of the primitive images of
-- this very word. No reordering of a hidden canonical list is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (_≤_; ≤-reflexive)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MayBinaryFactorization as Factorization
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rectangle
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayPrimitiveCofaces as Primitive
import HopfInvariantOne.Algebra.MayAssociatedGraded as Gr

module Construction (q g b : ℕ) where
  module R = Rectangle.Construction q g b
  module F = Factorization.Construction q

  bitFactors : (v : R.W.Variable) (size shift : ℕ) → Bits.Mask size → List F.BinaryFactor
  bitFactors v zero shift tt = []
  bitFactors v (suc size) shift (false , rest) = bitFactors v size (suc shift) rest
  bitFactors v (suc size) shift (true , rest) = (v , shift) ∷ bitFactors v size (suc shift) rest

  bit-product : (v : R.W.Variable) (size shift : ℕ) (m : Bits.Mask size)
    → F.productFactors (bitFactors v size shift m) ≡ R.W.M.power FCM.⟦ v ⟧ (Bits.sumPowersFrom shift m)
  bit-product v zero shift tt = refl
  bit-product v (suc size) shift (false , rest) = bit-product v size (suc shift) rest
  bit-product v (suc size) shift (true , rest) =
    cong (F.factorMonomial (v , shift) FCM.·_) (bit-product v size (suc shift) rest)
    ∙ F.power-add FCM.⟦ v ⟧ (CF.twoPower shift) (Bits.sumPowersFrom (suc shift) rest)

  bit-cost : (v : R.W.Variable) (size shift : ℕ) (m : Bits.Mask size)
    → F.sumCosts (bitFactors v size shift m) ≡ R.W.cost v · Bits.numberTrue m
  bit-cost v zero shift tt = Nat.0≡m·0 (R.W.cost v)
  bit-cost v (suc size) shift (false , rest) = bit-cost v size (suc shift) rest
  bit-cost v (suc size) shift (true , rest) = cong (R.W.cost v +_) (bit-cost v size (suc shift) rest)
    ∙ sym (Nat.·-suc (R.W.cost v) (Bits.numberTrue rest))

  rowFactors : (slot : Fin.Fin q) → (Fin.Fin g → Bits.Mask b) → List F.BinaryFactor
  rowFactors slot row = F.flattenFin g (λ i → bitFactors (slot , Fin.toℕ i) b zero (row i))

  row-product : (slot : Fin.Fin q) (row : Fin.Fin g → Bits.Mask b)
    → F.productFactors (rowFactors slot row) ≡ R.encodeRow slot row
  row-product slot row = F.flatten-product g (λ i → bitFactors (slot , Fin.toℕ i) b zero (row i))
    ∙ F.productFin-cong g (λ i → F.productFactors (bitFactors (slot , Fin.toℕ i) b zero (row i)))
      (λ i → R.W.M.power FCM.⟦ slot , Fin.toℕ i ⟧ (Bits.bitValue (row i)))
      (λ i → bit-product (slot , Fin.toℕ i) b zero (row i)
        ∙ cong (R.W.M.power FCM.⟦ slot , Fin.toℕ i ⟧) (Bits.sumPowers-value (row i)))

  row-cost : (slot : Fin.Fin q) (row : Fin.Fin g → Bits.Mask b)
    → F.sumCosts (rowFactors slot row) ≡ Weight.sumFin g (λ i → R.W.generatorCost (Fin.toℕ i) · Bits.numberTrue (row i))
  row-cost slot row = F.flatten-cost g (λ i → bitFactors (slot , Fin.toℕ i) b zero (row i))
    ∙ Weight.sumFin-cong g (λ i → F.sumCosts (bitFactors (slot , Fin.toℕ i) b zero (row i)))
      (λ i → R.W.generatorCost (Fin.toℕ i) · Bits.numberTrue (row i))
      (λ i → bit-cost (slot , Fin.toℕ i) b zero (row i))

  factors : R.Rows → List F.BinaryFactor
  factors rows = F.flattenFin q (λ slot → rowFactors slot (rows slot))

  product : (rows : R.Rows) → F.productFactors (factors rows) ≡ R.encode rows
  product rows = F.flatten-product q (λ slot → rowFactors slot (rows slot))
    ∙ F.productFin-cong q (λ slot → F.productFactors (rowFactors slot (rows slot)))
      (λ slot → R.encodeRow slot (rows slot)) (λ slot → row-product slot (rows slot))

  cost : (rows : R.Rows) → F.sumCosts (factors rows) ≡ R.rowWeight rows
  cost rows = F.flatten-cost q (λ slot → rowFactors slot (rows slot))
    ∙ Weight.sumFin-cong q (λ slot → F.sumCosts (rowFactors slot (rows slot)))
      (λ slot → Weight.sumFin g (λ i → R.W.generatorCost (Fin.toℕ i) · Bits.numberTrue (rows slot i)))
      (λ slot → row-cost slot (rows slot))

  exact-weight : (rows : R.Rows) → R.W.weight (R.encode rows) ≡ F.sumCosts (factors rows)
  exact-weight rows = R.weight-exact rows ∙ sym (cost rows)

  module Coface (position : Fin.Fin (suc (suc q))) where
    private
      module C = Primitive.Coface q position
      module Source = Filtration.Construction q
      module Target = Filtration.Construction (suc q)

    on-rectangle : (rows : R.Rows)
      → Gr.face (F.sumCosts (factors rows)) q position .fst
          (Gr.monomialClass q (F.sumCosts (factors rows)) (R.encode rows) (≤-reflexive (exact-weight rows)))
        ≡ Gr.Quotient.class (F.sumCosts (factors rows)) (suc q) (C.primitiveWordFiltered (factors rows))
    on-rectangle rows = cong (Gr.Quotient.class (F.sumCosts (factors rows)) (suc q))
      (kerGroup≡ (Target.Level.discard (F.sumCosts (factors rows)))
        (cong (λ m → Full.face q position .fst (Source.P.monomial-value m)) (sym (product rows))
          ∙ sym (C.imageWord-image (factors rows))))
      ∙ C.word-quotient-equality (factors rows)
