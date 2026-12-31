{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarDoubles where

-- The first two doubles of a class detected by h₂h₄, and the
-- resulting injection on the preceding stem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List using ([]; _∷_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
import NuStarAxis
open import SteenrodChains using (_#_; Chain)
open import FreeSteenrodLayer using (module Layer)
open import AdamsDoubleReadout using (module At)
import TowerDoubleLift as Track
import TwoCellOperations as Cell
import FirstSquare as One
import SphericalBoundary
import RestrictRow
open import StableProfiles
open import StableTower
import StableTimeline

private
  module A = At 62 using (S; Hit; Reads; twice)
  module H = Track.At 62 using (Step)
  tail : Chain → Chain
  tail [] = []
  tail (_ ∷ z) = z
  module E₂ = Layer P2 43 using (fundamental; Idx)
  i₂ : E₂.Idx
  i₂ = 9 , tt
  module E₃ = Layer P3 42 using (fundamental; Idx)
  i₃ : E₃.Idx
  i₃ = 8 , tt
  module E₄ = Layer P4 41 using (fundamental; Idx)
  i₄ : E₄.Idx
  i₄ = 6 , tt

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₄; t₃; X₂; o₂; module B₂; X₃; o₃; module B₃; module D₃; module R₃′; X₄; o₄; module C₄;
     module R₄′; h₂; h₁)
  a₂ = ST.∣ o₂ i₂ ∣₂
  a₃ = ST.∣ o₃ i₃ ∣₂
  a₄ = ST.∣ o₄ i₄ ∣₂
  module L₄ = C₄.Axis i₄ using (r)

  private
    module M₂ = Track.Coordinate P2 42 X₂ o₂ i₂ using (step)
    module M₃ = Track.Coordinate P3 41 X₃ o₃ i₃ using (step)
    module M = D₃.Single i₃ tt using (onto)

  abstract
    step₂ : H.Step {X₂} {X₃} (B₂.proj 63) a₂ a₃
    step₂ = M₂.step a₃ (R₃′.boundary i₃) (R₃′.incidence (snd t₃) i₃) λ z →
      Cell.AtLayer.Along.leading P2 42 21 A.twice z (9 # (1 ∷ [])) (tail (R3 8)) tt
        ∙ One.natural z 64 (E₂.fundamental 9)

    step₃ : H.Step {X₃} {X₄} (B₃.proj 63) a₃ a₄
    step₃ = M₃.step a₄ (R₄′.boundary i₄) (R₄′.incidence (snd t₄) i₄) λ z →
      Cell.AtLayer.Along.leading P3 41 22 A.twice z (8 # (1 ∷ [])) (tail (R4 6)) tt
        ∙ One.natural z 64 (E₃.fundamental 8)

    invisible₄ : (x : π' 64 X₄) → isInKer (B₃.proj 63) x → isInKer L₄.r x
    invisible₄ = SphericalBoundary.At.on-kernel 63 B₃.S.q a₄ (R₄′.boundary i₄)
      (R₄′.incidence (snd t₄) i₄)
      (RestrictRow.AtLayer.on-sphere P3 41 22 (R4 6) tt)

    hit₃ : A.Hit X₃ a₃
    hit₃ = T.rec T.squash₁ (λ { (v , nz) → T.map
      (λ { (w , live , _) → w , live }) (step₂ v nz) }) (NuStarAxis.Over.hit t)

    mono : isInjective (B₃.proj 62)
    mono = T.rec (isPropIsInjective (B₃.proj 62))
      (λ { (v , nz) → D₃.injects 62 (M.onto ST.∣ v ∣₂ nz) }) hit₃
