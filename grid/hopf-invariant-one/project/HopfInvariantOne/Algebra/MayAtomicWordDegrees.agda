{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayAtomicWordDegrees where

-- Enlarging both axes of the rectangle keeps all binary edges and
-- their actual polynomial representatives fixed. Concatenating
-- across different internal degrees and weights adds their gradings.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (_≤_; <≤-trans)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import HopfInvariantOne.Algebra.MayAtomicTensorWords as Tensor
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.RectangularAtomicGrading as Grade
import HopfInvariantOne.Algebra.SquarefreeRectangles as Flat
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Atom
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rect
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Degree

sumWord : (n : ℕ) (cost : Tensor.Cell → ℕ) → Tensor.Word n → ℕ
sumWord zero cost tt = 0
sumWord (suc n) cost (c , w) = cost c + sumWord n cost w

sum-append : (n m : ℕ) (cost : Tensor.Cell → ℕ) (x : Tensor.Word n) (y : Tensor.Word m)
  → sumWord (n + m) cost (Tensor.append n m x y) ≡ sumWord n cost x + sumWord m cost y
sum-append zero m cost tt y = refl
sum-append (suc n) m cost (c , x) y = cong (cost c +_) (sum-append n m cost x y) ∙ Nat.+-assoc (cost c) _ _

mayCost internalCost : Tensor.Cell → ℕ
mayCost (j , t) = Weight.Construction.generatorCost 0 j · 1
internalCost (j , t) = Internal.xiDegree (suc j) · CF.twoPower t

module At (d : ℕ) where
  private rank = d · d
  module Code = Tensor.Rectangle d d
  module G = Grade.Construction d d

  degree : (q : ℕ) → Atom.Construction.Word rank q → ℕ
  degree q x = Internal.At.G.degree q (Words.Construction.At.encode d d q (Atom.Construction.factors rank q x))
  weight : (q : ℕ) → Atom.Construction.Word rank q → ℕ
  weight q x = Weight.Construction.weight q (Words.Construction.At.encode d d q (Atom.Construction.factors rank q x))

  cost-expand : (q : ℕ) (cost : Tensor.Cell → ℕ) (x : Atom.Construction.Word rank q) →
    Grade.sumWord rank q (λ i → cost (Code.coordinates i)) x ≡ sumWord q cost (Code.expand q x)
  cost-expand zero cost tt = refl
  cost-expand (suc q) cost (i , x) = cong (cost (Code.coordinates i) +_) (cost-expand q cost x)

  internal : (q : ℕ) (x : Atom.Construction.Word rank q) → degree q x ≡ sumWord q internalCost (Code.expand q x)
  internal q x = Degree.Formula.degree-encoded q d d (Words.Construction.At.rows d d q (Atom.Construction.factors rank q x))
    ∙ G.Graded.word-cost q x ∙ cost-expand q internalCost x

  may : (q : ℕ) (x : Atom.Construction.Word rank q) → weight q x ≡ sumWord q mayCost (Code.expand q x)
  may q x = Rect.Construction.weight-exact q d d (Words.Construction.At.rows d d q (Atom.Construction.factors rank q x))
    ∙ G.May.word-cost q x ∙ cost-expand q mayCost x

module Enlarge (d D : ℕ) (le : d ≤ D) where
  private
    r = d · d
    R = D · D
    module P = Flat.Rectangle d d
    module Q = Flat.Rectangle D D

  coord : F.Fin d → F.Fin D
  coord i = FP.fromℕ' D (F.toℕ i) (<≤-trans (FP.toℕ<n i) le)
  coord-value : (i : F.Fin d) → F.toℕ (coord i) ≡ F.toℕ i
  coord-value i = FP.toFromId' D (F.toℕ i) (<≤-trans (FP.toℕ<n i) le)

  atom : F.Fin r → F.Fin R
  atom i = Q.indices .fst (coord (invEq P.indices i .fst) , coord (invEq P.indices i .snd))

  atom-value : (i : F.Fin r) → Tensor.Rectangle.coordinates D D (atom i) ≡ Tensor.Rectangle.coordinates d d i
  atom-value i = cong (λ z → F.toℕ (z .fst) , F.toℕ (z .snd))
      (retEq Q.indices (coord (invEq P.indices i .fst) , coord (invEq P.indices i .snd)))
    ∙ cong₂ _,_ (coord-value (invEq P.indices i .fst)) (coord-value (invEq P.indices i .snd))

  liftWord : (q : ℕ) → Atom.Construction.Word r q → Atom.Construction.Word R q
  liftWord zero tt = tt
  liftWord (suc q) (i , x) = atom i , liftWord q x
  value : (q : ℕ) (x : Atom.Construction.Word r q) → Tensor.Rectangle.expand D D q (liftWord q x) ≡ Tensor.Rectangle.expand d d q x
  value zero tt = refl
  value (suc q) (i , x) = cong₂ _,_ (atom-value i) (value q x)

append : (r n m : ℕ) → Atom.Construction.Word r n → Atom.Construction.Word r m → Atom.Construction.Word r (n + m)
append r zero m tt y = y
append r (suc n) m (i , x) y = i , append r n m x y

expand-append : (d n m : ℕ) (x : Atom.Construction.Word (d · d) n) (y : Atom.Construction.Word (d · d) m)
  → Tensor.Rectangle.expand d d (n + m) (append (d · d) n m x y)
    ≡ Tensor.append n m (Tensor.Rectangle.expand d d n x) (Tensor.Rectangle.expand d d m y)
expand-append d zero m tt y = refl
expand-append d (suc n) m (i , x) y = cong (Tensor.Rectangle.coordinates d d i ,_) (expand-append d n m x y)
