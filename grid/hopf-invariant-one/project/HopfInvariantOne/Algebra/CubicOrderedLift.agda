{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CubicOrderedLift where

-- Lift the explicit ordered cubic primitive, including its two rotation
-- terms, to the normalized complex in its exact internal degree.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
open import Cubical.Algebra.CommRing using (IsCommRingHom)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicConcatenation as CC
import HopfInvariantOne.Algebra.CubicBoundary as CB
import HopfInvariantOne.Algebra.MilnorCoassociativity as Coassoc
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.CubicWordLifts as L

private
  yy : (s : ℕ) → s · 3 + s · 3 ≡ 3 · (s + s)
  yy s = solveℕ!
  xxy : (s : ℕ) → (s · 1 + s · 1) + (s · 1 + s · 3) ≡ 3 · (s + s)
  xxy s = solveℕ!
  yxx : (s : ℕ) → (s · 3 + (s · 1 + s · 1)) + s · 1 ≡ 3 · (s + s)
  yxx s = solveℕ!
  high-left : (s : ℕ) → (((s + s) + (s + s)) · 1 + s · 1) + s · 1 ≡ 3 · (s + s)
  high-left s = solveℕ!
  high-right : (s : ℕ) → s · 1 + (((s + s) + (s + s)) · 1 + s · 1) ≡ 3 · (s + s)
  high-right s = solveℕ!

module Construction (n : ℕ) where
  private
    s = MP.twoPower n
    d = 3 · (s + s)
    X = CB.h n
    Y = CP.F¹.frobenius n CP.One.y
    H = CB.h (suc (suc n))
    XX = X CP.One.· X
    C = H CP.One.· X
    YXX = Y CP.One.· XX
    XY = X CP.One.· Y
    F = CC.word₂ Y Y CP.Two.+ CC.word₂ XX XY CP.Two.+ CC.word₂ YXX X
    rot = CC.word₂ C X CP.Two.+ CC.word₂ X C
    xx = L.times (L.x n) (L.x n)
    cc = L.times (L.x (suc (suc n))) (L.x n)
    f : L.Two d F
    f = L.sum (L.sum (L.cast-degree (yy s) (L.pair (L.y n) (L.y n)))
          (L.cast-degree (xxy s) (L.pair xx (L.times (L.x n) (L.y n)))))
          (L.cast-degree (yxx s) (L.pair (L.times (L.y n) xx) (L.x n)))
    rot-lift : L.Two d rot
    rot-lift = L.sum (L.cast-degree (high-left s) (L.pair cc (L.x n)))
                     (L.cast-degree (high-right s) (L.pair (L.x n) cc))
    f-agrees : F ≡ CB.cubic-source n
    f-agrees = cong₂ CP.Two._+_ (cong₂ CP.Two._+_ refl (cong₂ CP.Two._·_
        (IsCommRingHom.pres· (CP.right₁ .snd) X X)
        (IsCommRingHom.pres· (CP.left₁ .snd) X Y)))
        (cong (CP.Two._· CP.left₁ .fst X) (IsCommRingHom.pres· (CP.right₁ .snd) Y XX
          ∙ cong (CP.Two._·_ (CP.right₁ .fst Y)) (IsCommRingHom.pres· (CP.right₁ .snd) X X)))
      ∙ (λ i → CP.F².cubic-source-expression
          (CF.HomPowers.preserves-frobenius CP.right₁ n CP.One.x i)
          (CF.HomPowers.preserves-frobenius CP.right₁ n CP.One.y i)
          (CF.HomPowers.preserves-frobenius CP.left₁ n CP.One.x i)
          (CF.HomPowers.preserves-frobenius CP.left₁ n CP.One.y i))

  explicit-source : L.Two (3 · CF.twoPower (suc n)) (CB.cubic-ordered-source n)
  explicit-source = L.cast-degree (cong (3 ·_) (Coassoc.twoPower-agrees (suc n)))
    (subst (L.Two d) (cong (CP.Two._+ rot) f-agrees) (L.sum f rot-lift))
