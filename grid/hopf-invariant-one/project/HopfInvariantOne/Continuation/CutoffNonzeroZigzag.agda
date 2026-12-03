{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CutoffNonzeroZigzag where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import HopfInvariantOne.Geometry.OrientedCutoffSecondarySquares as Square
import HopfInvariantOne.Geometry.OrientedCanonicalCutoffZigzag as Orient
import HopfInvariantOne.Geometry.CanonicalSixStageDetectedMilnorHit as Old
import HopfInvariantOne.Comparison.Homology as H₂
import HopfInvariantOne.Continuation.CutoffFirstLineTransport as Line

module At (r w : ℕ) (room : w ≤ 53 + r) (within : 17 ≤ w) where
  private module O = Orient.At r w room within using (Base; High; module Given)
  module On (old : O.Base) (wide : O.High) (joint : O.Given.Joint old wide) where
    private
      module S = Square.At.On r w room within old wide joint 70
      module L = Line.At r 17 (≤-trans within room) (joint .fst)
      module H = Line.At r w room wide
      module K = Old.Actual old using (h₄; nonzero)
      zero : {A B : AbGroup ℓ-zero} (f : AbGroupHom A B) {x : A .fst} →
        x ≡ AbGroupStr.0g (A .snd) → f .fst x ≡ AbGroupStr.0g (B .snd)
      zero f p = cong (f .fst) p ∙ IsGroupHom.pres1 (f .snd)

    -- Only the target on the looped arm and the source on the wide arm
    -- have to reflect zero. No inverse tower map is chosen.
    abstract
      hit : HSpace (S₊∙ 7) → isInjective S.old-target → isInjective S.high-source → H.Hit (r + 70)
      hit seven low high y ny vanishes = old-image-zero
        (S.old-naturality K.h₄ ∙ cong (S.Auxiliary.geometric-d₂ .fst) same
          ∙ sym (S.high-naturality y) ∙ zero S.high-target vanishes)
        where
        old-image-zero : Line.Nonzero (H₂.Construction.Homology S.Auxiliary.target)
          (S.old-target .fst (S.Original.geometric-d₂ .fst K.h₄))
        old-image-zero = λ eq → K.nonzero seven (low _ eq)
        same : S.old-source .fst K.h₄ ≡ S.high-source .fst y
        same = L.AtSixteen.single (1 , refl) (S.old-source .fst K.h₄) (S.high-source .fst y)
          (λ eq → old-image-zero (S.old-naturality K.h₄ ∙ zero S.Auxiliary.geometric-d₂ eq))
          (λ eq → ny (high y eq))
