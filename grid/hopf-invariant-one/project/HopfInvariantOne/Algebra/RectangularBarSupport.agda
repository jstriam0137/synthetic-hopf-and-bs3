{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularBarSupport where

-- Nonzero entries in the actual exterior-dual bar differential preserve
-- actual internal degree and May weight for every rectangle.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool; false; true; _≟_)
open import Cubical.Data.Bool.Properties using (false≢true)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as Fin
open import Cubical.Relation.Nullary using (yes; no; Dec)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words
import HopfInvariantOne.Algebra.RectangularCofaceLayouts as Layout
import HopfInvariantOne.Algebra.RectangularCofaceMatrix as Matrix
import HopfInvariantOne.Algebra.RectangularMatrixGrading as Grading
import HopfInvariantOne.Algebra.RectangularBarFaces as Faces
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.MayTensorWeight as Weight

private
  module B = CommRingStr (BoolCR .snd)
  module S = Sum.Summation AC.Scalars
  sum-false : (n : ℕ) (f : Fin.Fin n → Bool) → ((i : Fin.Fin n) → f i ≡ false) → S.sumFin n f ≡ false
  sum-false zero f p = refl
  sum-false (suc n) f p = cong₂ B._+_ (p Fin.zero) (sum-false n (λ i → f (Fin.suc i)) (λ i → p (Fin.suc i))) ∙ B.+IdL false

module Construction (g b : ℕ) where
  private size = g · b
  Word : ℕ → Type₀
  Word = Words.Construction.N.Word g b
  weight : (q : ℕ) → Word q → ℕ
  weight q w = Weight.Construction.weight q (Words.Construction.At.encode g b q w)
  degree : (q : ℕ) → Word q → ℕ
  degree q w = Internal.At.G.degree q (Words.Construction.At.encode g b q w)
  entry : (q : ℕ) → Word q → Word (suc q) → Fin.Fin (suc (suc q)) → Bool
  entry q w v i = Matrix.Matrix.value g b (Layout.layout q i) (Words.Construction.At.rows g b q w) (Words.Construction.At.rows g b (suc q) v)

  coefficient-sum : (q : ℕ) (w : Word q) (v : Word (suc q))
    → Dual.Construction.At.coefficient size (suc q) v (Dual.Construction.d size q .fst (Dual.Construction.At.basis size q w .fst true))
      ≡ S.sumFin (suc (suc q)) (entry q w v)
  coefficient-sum q w v = sym (cong₂ B._+_ (Faces.Construction.unit-zero g b q w v)
      (S.sum-cong (suc q) _ _ (λ i → Faces.Construction.later-face g b q i w v
        ∙ sym (Faces.Construction.maybe-coordinate g b q (Dual.Construction.C.F.tailFace size q i v) w)))
      ∙ B.+IdL _ ∙ sym (Dual.Construction.d-coefficient size q v (Dual.Construction.At.basis size q w .fst true)))

  module Selection (tag : ℕ → ℕ → Bool) where
    keep : (q : ℕ) → Word q → Bool
    keep q w = tag (degree q w) (weight q w)

    support : (q : ℕ) (w : Word q) (v : Word (suc q))
      → Dual.Construction.At.coefficient size (suc q) v (Dual.Construction.d size q .fst (Dual.Construction.At.basis size q w .fst true)) ≡ true
      → keep q w ≡ keep (suc q) v
    support q w v present = cases (keep q w ≟ keep (suc q) v)
      where
      survives : (i : Fin.Fin (suc (suc q))) → entry q w v i ≡ true → keep q w ≡ keep (suc q) v
      survives i h = cong₂ tag (Grading.Construction.actual-degree g b (Layout.layout q i) (Words.Construction.At.rows g b q w) (Words.Construction.At.rows g b (suc q) v) h)
        (Grading.Construction.actual-weight g b (Layout.layout q i) (Words.Construction.At.rows g b q w) (Words.Construction.At.rows g b (suc q) v) h)
      absent : (keep q w ≡ keep (suc q) v → Empty.⊥) → (i : Fin.Fin (suc (suc q))) → entry q w v i ≡ false
      absent neq i = inspect (entry q w v i) refl
        where
        inspect : (u : Bool) → entry q w v i ≡ u → u ≡ false
        inspect false p = refl
        inspect true p = Empty.rec (neq (survives i p))
      cases : Dec (keep q w ≡ keep (suc q) v) → keep q w ≡ keep (suc q) v
      cases (yes p) = p
      cases (no neq) = Empty.rec (false≢true (sym (coefficient-sum q w v ∙ sum-false (suc (suc q)) (entry q w v) (absent neq)) ∙ present))
