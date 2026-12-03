{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularAtomicGrading where

-- Numeric internal degree, May weight and cohomological degree of every
-- ordered atomic maskword and of its count-vector representative.
-- For a bit in generator-row j and column t the two weights are
-- (2^(j+1)-1)*2^t and 2*j+1.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.SquarefreeRectangles as Flat
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals as Pr
import HopfInvariantOne.Algebra.MayTensorWeight as W
import HopfInvariantOne.Algebra.MayBinaryRectangle as R
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Degree
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Atom
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Aug
import HopfInvariantOne.Algebra.ExteriorWordCounts as Count

atom-singleton : (n : ℕ) (i : F.Fin n) → Pr.atom n i .fst ≡ Bits.singleton i
atom-singleton (suc n) F.zero = refl
atom-singleton (suc n) (F.suc i) = cong (false ,_) (atom-singleton n i)

singleton-here : (n : ℕ) (i : F.Fin n) → Flat.lookup n (Bits.singleton i) i ≡ true
singleton-here (suc n) F.zero = refl
singleton-here (suc n) (F.suc i) = singleton-here n i

singleton-away : (n : ℕ) (i j : F.Fin n) → ¬ (i ≡ j) → Flat.lookup n (Bits.singleton i) j ≡ false
singleton-away (suc n) F.zero F.zero neq = Empty.rec (neq refl)
singleton-away (suc n) F.zero (F.suc j) neq = Flat.lookup-empty n j
singleton-away (suc n) (F.suc i) F.zero neq = refl
singleton-away (suc n) (F.suc i) (F.suc j) neq = singleton-away n i j (λ s → neq (cong F.suc s))

sumCounts : (n : ℕ) → (F.Fin n → ℕ) → E.Index n → ℕ
sumCounts zero f x = 0
sumCounts (suc n) f (k , x) = k · f F.zero + sumCounts n (λ i → f (F.suc i)) x

sum-zero : (n : ℕ) (f : F.Fin n → ℕ) → sumCounts n f (Aug.zero-index n) ≡ 0
sum-zero zero f = refl
sum-zero (suc n) f = sum-zero n (λ i → f (F.suc i))

sum-increment : (n : ℕ) (f : F.Fin n → ℕ) (i : F.Fin n) (x : E.Index n)
  → sumCounts n f (Count.increment n i x) ≡ f i + sumCounts n f x
sum-increment (suc n) f F.zero (k , x) = sym (Nat.+-assoc (f F.zero) (k · f F.zero) _)
sum-increment (suc n) f (F.suc i) (k , x) = cong (k · f F.zero +_) (sum-increment n (λ j → f (F.suc j)) i x)
  ∙ Nat.+-assoc (k · f F.zero) (f (F.suc i)) _ ∙ cong (_+ sumCounts n (λ j → f (F.suc j)) x) (Nat.+-comm (k · f F.zero) (f (F.suc i)))
  ∙ sym (Nat.+-assoc (f (F.suc i)) (k · f F.zero) _)

sumWord : (n q : ℕ) (f : F.Fin n → ℕ) → Atom.Construction.Word n q → ℕ
sumWord n zero f tt = 0
sumWord n (suc q) f (i , w) = f i + sumWord n q f w

counts-word : (n q : ℕ) (f : F.Fin n → ℕ) (w : Atom.Construction.Word n q)
  → sumCounts n f (Count.Construction.count n q w) ≡ sumWord n q f w
counts-word n zero f tt = sum-zero n f
counts-word n (suc q) f (i , w) = sum-increment n f i (Count.Construction.count n q w)
  ∙ cong (f i +_) (counts-word n q f w)

module Construction (g b : ℕ) where
  private
    n = g · b
    module P = Flat.Rectangle g b
    module T = Words.Construction g b
    module A = Atom.Construction n

  row : F.Fin n → P.Rows
  row i = P.unpack (Pr.atom n i .fst)

  private
    inj : (i j : F.Fin g) (k l : F.Fin b) → P.indices .fst (i , k) ≡ P.indices .fst (j , l)
      → (i , k) ≡ (j , l)
    inj i j k l e = sym (retEq P.indices (i , k)) ∙ cong (invEq P.indices) e ∙ retEq P.indices (j , l)
    on-row : (j : F.Fin g) (k : F.Fin b) → row (P.indices .fst (j , k)) j ≡ Bits.singleton k
    on-row j k = Flat.mask-ext b _ _ λ l → P.lookup-unpack _ j l
      ∙ cong (λ m → Flat.lookup n m (P.indices .fst (j , l))) (atom-singleton n (P.indices .fst (j , k)))
      ∙ cases l (FP.discreteFin k l)
      where
      cases : (l : F.Fin b) → Dec (k ≡ l) → Flat.lookup n (Bits.singleton (P.indices .fst (j , k))) (P.indices .fst (j , l))
        ≡ Flat.lookup b (Bits.singleton k) l
      cases l (yes e) = cong (λ h → Flat.lookup n (Bits.singleton (P.indices .fst (j , k))) (P.indices .fst (j , h))) (sym e)
        ∙ singleton-here n (P.indices .fst (j , k)) ∙ sym (singleton-here b k) ∙ cong (Flat.lookup b (Bits.singleton k)) e
      cases l (no neq) = singleton-away n _ _ (λ eq → neq (cong snd (inj j j k l eq))) ∙ sym (singleton-away b k l neq)
    off-row : (j i : F.Fin g) (k : F.Fin b) → ¬ (i ≡ j) → row (P.indices .fst (j , k)) i ≡ Bits.emptyMask b
    off-row j i k neq = Flat.all-false-empty b _ λ l → P.lookup-unpack _ i l
      ∙ cong (λ m → Flat.lookup n m (P.indices .fst (i , l))) (atom-singleton n (P.indices .fst (j , k)))
      ∙ singleton-away n _ _ (λ eq → neq (sym (cong fst (inj j i k l eq))))

  module RowMeasure (cost : F.Fin g → ℕ) (measure : Bits.Mask b → ℕ) (values : F.Fin b → ℕ)
    (empty-zero : measure (Bits.emptyMask b) ≡ 0) (singleton-value : (j : F.Fin b) → measure (Bits.singleton j) ≡ values j) where
    measure-row : P.Rows → ℕ
    measure-row r = W.sumFin g λ j → cost j · measure (r j)
    cost-index : F.Fin n → ℕ
    cost-index i = cost (invEq P.indices i .fst) · values (invEq P.indices i .snd)
    at-pair : (j : F.Fin g) (k : F.Fin b) → measure-row (row (P.indices .fst (j , k))) ≡ cost j · values k
    at-pair j k = W.sumFin-single g j (cost j · values k) _
      (cong (cost j ·_) (cong measure (on-row j k) ∙ singleton-value k))
      (λ i ne → cong (cost i ·_) (cong measure (off-row j i k ne) ∙ empty-zero) ∙ sym (Nat.0≡m·0 (cost i)))
    atom-cost : (i : F.Fin n) → measure-row (row i) ≡ cost-index i
    atom-cost i = cong (λ z → measure-row (row z)) (sym (secEq P.indices i)) ∙ at-pair (invEq P.indices i .fst) (invEq P.indices i .snd)
    word-cost : (q : ℕ) (v : A.Word q)
      → W.sumFin q (λ s → measure-row (T.At.rows q (A.factors q v) s)) ≡ sumWord n q cost-index v
    word-cost zero tt = refl
    word-cost (suc q) (i , v) = cong₂ _+_ (atom-cost i) (word-cost q v)
    count-cost : (q : ℕ) (z : Count.Construction.Index n q)
      → W.sumFin q (λ s → measure-row (T.At.rows q (A.factors q (Count.Construction.representative n q z .fst)) s))
        ≡ sumCounts n cost-index (z .fst)
    count-cost q z = word-cost q (Count.Construction.representative n q z .fst)
      ∙ sym (counts-word n q cost-index (Count.Construction.representative n q z .fst))
      ∙ cong (sumCounts n cost-index) (Count.Construction.representative n q z .snd)

  module May = RowMeasure (λ i → W.Construction.generatorCost 0 (F.toℕ i)) Bits.numberTrue (λ _ → 1) (Bits.empty-count b) Bits.singleton-count
  module Graded = RowMeasure (λ i → Internal.xiDegree (suc (F.toℕ i))) Bits.bitValue (λ t → CF.twoPower (F.toℕ t))
    (Bits.empty-value b) Bits.singleton-value

  weight-count : (q : ℕ) (z : Count.Construction.Index n q) →
    W.Construction.weight q (T.At.encode q (A.factors q (Count.Construction.representative n q z .fst))) ≡ sumCounts n May.cost-index (z .fst)
  weight-count q z = R.Construction.weight-exact q g b (T.At.rows q (A.factors q (Count.Construction.representative n q z .fst))) ∙ May.count-cost q z

  degree-count : (q : ℕ) (z : Count.Construction.Index n q) →
    Internal.At.G.degree q (T.At.encode q (A.factors q (Count.Construction.representative n q z .fst))) ≡ sumCounts n Graded.cost-index (z .fst)
  degree-count q z = Degree.Formula.degree-encoded q g b (T.At.rows q (A.factors q (Count.Construction.representative n q z .fst))) ∙ Graded.count-cost q z
