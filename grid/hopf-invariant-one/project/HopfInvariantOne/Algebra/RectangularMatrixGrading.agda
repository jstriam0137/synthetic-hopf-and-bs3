{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularMatrixGrading where

-- Every nonzero rectangular coface coefficient preserves the actual
-- May weight and the actual internal Milnor degree. This includes the
-- two unit insertions and all positions; no numerical bound or table
-- is used. These are the gradings on the literal encoded monomials.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; doubleℕ)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as Fin
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.MayBinaryWeight as Binary
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rectangle
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Degree
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as All
import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients as C
import HopfInvariantOne.Algebra.RectangularCofaceLayouts as Layouts
import HopfInvariantOne.Algebra.RectangularCofaceMatrix as Matrix
open Layouts using (Layout; insert; split; retain)

private
  and-left : (a b : Bool) → a and b ≡ true → a ≡ true
  and-left false b p = Empty.rec (false≢true p)
  and-left true b p = refl
  and-right : (a b : Bool) → a and b ≡ true → b ≡ true
  and-right false b p = Empty.rec (false≢true p)
  and-right true b p = p

count-split : (n : ℕ) (a b c : Bits.Mask n) → C.partition n a b c ≡ true
  → Bits.numberTrue c ≡ Bits.numberTrue a + Bits.numberTrue b
count-split zero tt tt tt p = refl
count-split (suc n) (false , a) (false , b) (false , c) p = count-split n a b c p
count-split (suc n) (false , a) (false , b) (true , c) p = Empty.rec (false≢true p)
count-split (suc n) (false , a) (true , b) (false , c) p = Empty.rec (false≢true p)
count-split (suc n) (false , a) (true , b) (true , c) p = cong suc (count-split n a b c p)
  ∙ sym (Nat.+-suc (Bits.numberTrue a) (Bits.numberTrue b))
count-split (suc n) (true , a) (false , b) (false , c) p = Empty.rec (false≢true p)
count-split (suc n) (true , a) (false , b) (true , c) p = cong suc (count-split n a b c p)
count-split (suc n) (true , a) (true , b) (u , c) p = Empty.rec (false≢true p)

value-split : (n : ℕ) (a b c : Bits.Mask n) → C.partition n a b c ≡ true
  → Bits.bitValue c ≡ Bits.bitValue a + Bits.bitValue b
value-split zero tt tt tt p = refl
value-split (suc n) (false , a) (false , b) (false , c) p = cong doubleℕ (value-split n a b c p)
  ∙ Binary.double-add (Bits.bitValue a) (Bits.bitValue b)
value-split (suc n) (false , a) (false , b) (true , c) p = Empty.rec (false≢true p)
value-split (suc n) (false , a) (true , b) (false , c) p = Empty.rec (false≢true p)
value-split (suc n) (false , a) (true , b) (true , c) p = cong suc
  (cong doubleℕ (value-split n a b c p) ∙ Binary.double-add (Bits.bitValue a) (Bits.bitValue b))
  ∙ sym (Nat.+-suc (doubleℕ (Bits.bitValue a)) (doubleℕ (Bits.bitValue b)))
value-split (suc n) (true , a) (false , b) (false , c) p = Empty.rec (false≢true p)
value-split (suc n) (true , a) (false , b) (true , c) p = cong suc
  (cong doubleℕ (value-split n a b c p) ∙ Binary.double-add (Bits.bitValue a) (Bits.bitValue b))
value-split (suc n) (true , a) (true , b) (u , c) p = Empty.rec (false≢true p)

module Construction (g b : ℕ) where
  module M = Matrix.Matrix g b
  private module P = M.C.Pack

  module Measure (atom : Fin.Fin g → ℕ) (size : Bits.Mask b → ℕ)
    (empty-size : size (Bits.emptyMask b) ≡ 0)
    (split-size : (a d c : Bits.Mask b) → C.partition b a d c ≡ true → size c ≡ size a + size d) where

    row : M.L.Row → ℕ
    row r = Weight.sumFin g (λ i → atom i · size (r i))

    total : {n : ℕ} → M.L.Rows n → ℕ
    total {n} rs = Weight.sumFin n (λ s → row (rs s))

    empty-row : row M.L.emptyRow ≡ 0
    empty-row = Weight.sumFin-zero g _ (λ i → cong (atom i ·_) empty-size ∙ sym (Nat.0≡m·0 (atom i)))

    partition-add : (a d c : M.L.Row) → C.partition (g · b) (P.pack a) (P.pack d) (P.pack c) ≡ true
      → row c ≡ row a + row d
    partition-add a d c p = Weight.sumFin-cong g _ _
        (λ i → cong (atom i ·_) (split-size (a i) (d i) (c i)
          (All.all-sound g _ (M.C.packed-partition a d c ∙ p) i)) ∙ sym (Nat.·-distribˡ (atom i) (size (a i)) (size (d i))))
      ∙ Weight.sumFin-additive g (λ i → atom i · size (a i)) (λ i → atom i · size (d i))

    preserves : {n : ℕ} (l : Layout n) (rs : M.L.Rows n) (target : M.L.Rows (suc n))
      → M.value l rs target ≡ true → total rs ≡ total target
    preserves {n} insert rs target p = cong total (sym (M.equal-sound n _ _ tails))
      ∙ sym (cong (_+ total (λ i → target (Fin.suc i))) (cong row (M.C.equalRows-sound _ _ head) ∙ empty-row))
      where
      head = and-left (M.C.equalRows (target Fin.zero) M.L.emptyRow) (M.equal n (λ i → target (Fin.suc i)) rs) p
      tails = and-right (M.C.equalRows (target Fin.zero) M.L.emptyRow) (M.equal n (λ i → target (Fin.suc i)) rs) p
    preserves {suc n} split rs target p = cong₂ _+_ (partition-add (target Fin.zero) (target Fin.one) (rs Fin.zero) (and-left a d p))
      (cong total (sym (M.equal-sound n _ _ (and-right a d p))))
      ∙ sym (Nat.+-assoc (row (target Fin.zero)) (row (target Fin.one)) (total (λ i → target (Fin.suc (Fin.suc i)))))
      where
      a = C.partition (g · b) (P.pack (target Fin.zero)) (P.pack (target Fin.one)) (P.pack (rs Fin.zero))
      d = M.equal n (λ i → target (Fin.suc (Fin.suc i))) (λ i → rs (Fin.suc i))
    preserves (retain l) rs target p = cong₂ _+_ (cong row (sym (M.C.equalRows-sound _ _ (and-left a d p))))
      (preserves l _ _ (and-right a d p))
      where
      a = M.C.equalRows (target Fin.zero) (rs Fin.zero)
      d = M.value l (λ i → rs (Fin.suc i)) (λ i → target (Fin.suc i))

  module May = Measure (λ i → Weight.Construction.generatorCost 0 (Fin.toℕ i)) Bits.numberTrue
    (Bits.empty-count b) (count-split b)
  module Grading = Measure (λ i → Internal.xiDegree (suc (Fin.toℕ i))) Bits.bitValue (Bits.empty-value b) (value-split b)

  actual-weight : {n : ℕ} (l : Layout n) (rs : M.L.Rows n) (target : M.L.Rows (suc n))
    → M.value l rs target ≡ true
    → Weight.Construction.weight n (Rectangle.Construction.encode n g b rs)
      ≡ Weight.Construction.weight (suc n) (Rectangle.Construction.encode (suc n) g b target)
  actual-weight {n} l rs target p = Rectangle.Construction.weight-exact n g b rs
    ∙ May.preserves l rs target p ∙ sym (Rectangle.Construction.weight-exact (suc n) g b target)

  actual-degree : {n : ℕ} (l : Layout n) (rs : M.L.Rows n) (target : M.L.Rows (suc n))
    → M.value l rs target ≡ true
    → Internal.At.G.degree n (Rectangle.Construction.encode n g b rs)
      ≡ Internal.At.G.degree (suc n) (Rectangle.Construction.encode (suc n) g b target)
  actual-degree {n} l rs target p = Degree.Formula.degree-encoded n g b rs
    ∙ Grading.preserves l rs target p ∙ sym (Degree.Formula.degree-encoded (suc n) g b target)
