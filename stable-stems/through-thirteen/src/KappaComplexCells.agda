{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaComplexCells where

-- The cellular gaps of the complex for any compatible defining
-- system, supplied together with its three adjacent Steenrod tests.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
open import ConeSquareTransfer using (Detects)
open import KappaAugmented using (Required)
import FourCell
open Required

private
  off = Sphere.Initial.other-degree
  gap = FourCell.At.gap

module OnCells (g : S₊∙ 29 →∙ S₊∙ 26) (J : S₊∙ 31 →∙ PointedArrow.Cofiber g)
  (a : S₊∙ 32 →∙ PointedArrow.Cofiber J) where
  Y = PointedArrow.Cofiber a
  abstract
    combine : Detects 26 4 Y → Detects 30 2 Y → Detects 32 1 Y → Required Y
    y₁₇ (combine _ _ _) = gap a 16 (off 31 15 (<→≢ (15 , refl)))
      (gap J 16 (off 30 15 (<→≢ (14 , refl)))
        (gap g 16 (off 28 15 (<→≢ (12 , refl))) (off 25 16 (<→≢ (8 , refl)))))
    y₁₈ (combine _ _ _) = gap a 17 (off 31 16 (<→≢ (14 , refl)))
      (gap J 17 (off 30 16 (<→≢ (13 , refl)))
        (gap g 17 (off 28 16 (<→≢ (11 , refl))) (off 25 17 (<→≢ (7 , refl)))))
    y₁₉ (combine _ _ _) = gap a 18 (off 31 17 (<→≢ (13 , refl)))
      (gap J 18 (off 30 17 (<→≢ (12 , refl)))
        (gap g 18 (off 28 17 (<→≢ (10 , refl))) (off 25 18 (<→≢ (6 , refl)))))
    y₂₀ (combine _ _ _) = gap a 19 (off 31 18 (<→≢ (12 , refl)))
      (gap J 19 (off 30 18 (<→≢ (11 , refl)))
        (gap g 19 (off 28 18 (<→≢ (9 , refl))) (off 25 19 (<→≢ (5 , refl)))))
    y₂₁ (combine _ _ _) = gap a 20 (off 31 19 (<→≢ (11 , refl)))
      (gap J 20 (off 30 19 (<→≢ (10 , refl)))
        (gap g 20 (off 28 19 (<→≢ (8 , refl))) (off 25 20 (<→≢ (4 , refl)))))
    y₂₂ (combine _ _ _) = gap a 21 (off 31 20 (<→≢ (10 , refl)))
      (gap J 21 (off 30 20 (<→≢ (9 , refl)))
        (gap g 21 (off 28 20 (<→≢ (7 , refl))) (off 25 21 (<→≢ (3 , refl)))))
    y₂₃ (combine _ _ _) = gap a 22 (off 31 21 (<→≢ (9 , refl)))
      (gap J 22 (off 30 21 (<→≢ (8 , refl)))
        (gap g 22 (off 28 21 (<→≢ (6 , refl))) (off 25 22 (<→≢ (2 , refl)))))
    y₂₄ (combine _ _ _) = gap a 23 (off 31 22 (<→≢ (8 , refl)))
      (gap J 23 (off 30 22 (<→≢ (7 , refl)))
        (gap g 23 (off 28 22 (<→≢ (5 , refl))) (off 25 23 (<→≢ (1 , refl)))))
    y₂₅ (combine _ _ _) = gap a 24 (off 31 23 (<→≢ (7 , refl)))
      (gap J 24 (off 30 23 (<→≢ (6 , refl)))
        (gap g 24 (off 28 23 (<→≢ (4 , refl))) (off 25 24 (<→≢ (0 , refl)))))
    y₂₇ (combine _ _ _) = gap a 26 (off 31 25 (<→≢ (5 , refl)))
      (gap J 26 (off 30 25 (<→≢ (4 , refl)))
        (gap g 26 (off 28 25 (<→≢ (2 , refl))) (off 25 26 (λ p → <→≢ (0 , refl) (sym p)))))
    y₂₈ (combine _ _ _) = gap a 27 (off 31 26 (<→≢ (4 , refl)))
      (gap J 27 (off 30 26 (<→≢ (3 , refl)))
        (gap g 27 (off 28 26 (<→≢ (1 , refl))) (off 25 27 (λ p → <→≢ (1 , refl) (sym p)))))
    y₂₉ (combine _ _ _) = gap a 28 (off 31 27 (<→≢ (3 , refl)))
      (gap J 28 (off 30 27 (<→≢ (2 , refl)))
        (gap g 28 (off 28 27 (<→≢ (0 , refl))) (off 25 28 (λ p → <→≢ (2 , refl) (sym p)))))
    y₃₁ (combine _ _ _) = gap a 30 (off 31 29 (<→≢ (1 , refl)))
      (gap J 30 (off 30 29 (<→≢ (0 , refl)))
        (gap g 30 (off 28 29 (λ p → <→≢ (0 , refl) (sym p))) (off 25 30 (λ p → <→≢ (4 , refl) (sym p)))))
    four (combine h _ _) = h
    two (combine _ h _) = h
    one (combine _ _ h) = h

open import EpsilonNu using (ν₂₆)
import KappaLadder
import FourfoldFactor
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise)
open import LowProducts using (η)
open import EpsilonBracket using (Representative; module On)

module For (w : Representative) where
  module F = On.Four w
  module At (p : F.Outer.LeftNull) (q : F.Outer.RightNull) (r : F.Inner.RightNull)
    (s : F.Outer.representative p q ≡ const∙ _ _) (t : F.Inner.representative q r ≡ const∙ _ _) where
    private
      b = raise 17 9 8 (fst w)
      module U = FourfoldFactor.For b ν₂₆ (η 26) (degree 29 2) p q r
      module A = U.At s t
      module L = KappaLadder.For.At w p q r s t

    abstract
      required : Required L.Y
      required = OnCells.combine ν₂₆ U.J A.a L.four L.two L.one
