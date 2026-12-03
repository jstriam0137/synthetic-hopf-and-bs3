{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalDiagonalFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; inj-+m)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; ≤SumRight; ≤-sucℕ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Continuation.SuppliedStageFiniteness using (remaining)
open import HopfInvariantOne.Continuation.CanonicalStageView using (conservation)
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.SmashStaircaseCohomology as Stair
import HopfInvariantOne.Continuation.CanonicalCellFaces as Cell

private
  arrange : (b c i j m n r : ℕ) → (suc (m + b) + (suc (n + c) + r)) + (i + j)
    ≡ suc ((m + i) + b) + (suc ((n + j) + c) + r)
  arrange b c i j m n r = solveℕ!
  first-index : (n i j : ℕ) → suc n + (i + j) ≡ i + suc (n + j)
  first-index n i j = solveℕ!
  tail-index : (n i j : ℕ) → suc n + (i + j) ≡ n + (suc i + j)
  tail-index n i j = solveℕ!

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits)
  (t : Canonical.Factor.Continuation c w fits′) where

  private
    module F = Canonical.Factor.On b w fits s
    module G = Canonical.Factor.On c w fits′ t
    module K (d : ℕ) = Stair.At F.X G.X F.step G.step d
    module P = Cell.At b c w fits fits′ s t
    total : ℕ → ℕ
    total r = (7 + b) + ((7 + c) + r)
    vertex : (i j d r : ℕ) → r ≤ w → i + j ≤ 5 → suc d + (i + j) ≡ total r → K.Face d i j
    vertex i j d r within depth grade = subst test (inj-+m (balance ∙ sym grade))
      (P.Pair.face i j ib jb r within)
      where
      test : ℕ → Type₀
      test q = isSurjective (coHomHom∙ {G = ℤ/2} q
        (PointedArrow.quotient (F.step i) ⋀→∙ PointedArrow.quotient (G.step j)))
      ib = ≤-trans (≤SumLeft {n = i} {k = j}) depth
      jb = ≤-trans (≤SumRight {n = j} {k = i}) depth
      balance = arrange b c i j (remaining 6 i) (remaining 6 j) r
        ∙ cong₂ (λ z z′ → suc (z + b) + (suc (z′ + c) + r))
            (conservation 6 i (≤-trans ib ≤-sucℕ)) (conservation 6 j (≤-trans jb ≤-sucℕ))

  faces : (n i j d r : ℕ) → r ≤ w → n + (i + j) ≤ 5 → suc d + (n + (i + j)) ≡ total r → K.Faces d n i j
  faces zero i j d r within depth grade = vertex i j d r within depth grade
  faces (suc n) i j d r within depth grade =
    vertex i (suc (n + j)) d r within (subst (_≤ 5) p depth) (sym (cong (suc d +_) p) ∙ grade) ,
    faces n (suc i) j d r within (subst (_≤ 5) q depth) (sym (cong (suc d +_) q) ∙ grade)
    where
    p = first-index n i j
    q = tail-index n i j
