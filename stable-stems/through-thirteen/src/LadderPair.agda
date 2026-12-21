{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LadderPair where

-- The three adjacent squares of the four-cell complex. Each
-- calculation uses only the projection of the next attaching map,
-- so no choice of nullhomotopies affects the result.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import FourCell
open import ConeSquareTransfer using (Detects; EmptyAt; Null; restrict; transfer; module Pair)
private off = Sphere.Initial.other-degree

module Ladder (ν₂₆ : S₊∙ 29 →∙ S₊∙ 26) (η₃₀ : S₊∙ 31 →∙ S₊∙ 30)
  (d : S₊∙ 32 →∙ S₊∙ 32) (even : Null 32 d)
  (first : Detects 26 4 (PointedArrow.Cofiber ν₂₆))
  (second : Detects 30 2 (PointedArrow.Cofiber η₃₀))
  (third : Detects 32 1 (PointedArrow.Cofiber d))
  (J : S₊∙ 31 →∙ PointedArrow.Cofiber ν₂₆) (p : connecting∙ (fst ν₂₆) ∘∙ J ≡ η₃₀)
  (a : S₊∙ 32 →∙ PointedArrow.Cofiber J) (e : connecting∙ (fst J) ∘∙ a ≡ d)
  (gap₂ : EmptyAt 32 (PointedArrow.Cofiber ν₂₆)) (kill : Null 32 a) where
  Y = PointedArrow.Cofiber a
  private
    module A = Pair 28 30 ν₂₆ J η₃₀ p
    module B = Pair 30 31 J a d e
    abstract
      gap : EmptyAt 31 (PointedArrow.Cofiber ν₂₆)
      gap = FourCell.At.gap ν₂₆ 30 (off 28 29 (λ p → <→≢ (0 , refl) (sym p)))
        (off 25 30 (λ p → <→≢ (4 , refl) (sym p)))

      middle : Detects 30 2 (PointedArrow.Cofiber J)
      middle = transfer 30 2 A.comparison
        (A.lower (off 25 29 (λ p → <→≢ (3 , refl) (sym p)))
          (off 30 28 (<→≢ (1 , refl))) (λ y → off 30 29 (<→≢ (0 , refl)) _))
        (A.upper (off 29 31 (λ p → <→≢ (1 , refl) (sym p))) (λ y → cong (coHomFun∙ {G = ℤ/2} 31 J) (gap y) ∙ IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} 31 J)))) second

  abstract
    four : Detects 26 4 Y
    four = restrict 25 4 a (off 31 24 (<→≢ (6 , refl)))
      (restrict 25 4 J (off 30 24 (<→≢ (5 , refl))) first)

    two : Detects 30 2 Y
    two = restrict 29 2 a (off 31 28 (<→≢ (2 , refl))) middle

    one : Detects 32 1 Y
    one = transfer 32 1 B.comparison
      (B.lower gap₂ (off 31 30 (<→≢ (0 , refl))) even)
      (B.upper (off 31 32 (λ p → <→≢ (0 , refl) (sym p)))
        kill) third
