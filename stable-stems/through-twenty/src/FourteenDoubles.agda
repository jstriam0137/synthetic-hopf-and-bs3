{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenDoubles where

-- The Sq¹ terms along the degree-60 observations, and the
-- vanishing of the same observations on spherical boundaries.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List using ([]; _∷_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; isSurjective)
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
  module A = At 58 using (S; Hit; Reads; twice)
  module H = Track.At 58 using (Step)
  tail : Chain → Chain
  tail [] = []
  tail (_ ∷ z) = z
  module E₂ = Layer P2 43 using (fundamental; Idx)
  i₂ : E₂.Idx
  i₂ = 6 , tt
  module E₃ = Layer P3 42 using (fundamental; Idx)
  i₃ : E₃.Idx
  i₃ = 5 , tt
  module E₄ = Layer P4 41 using (fundamental; Idx)
  i₄ : E₄.Idx
  i₄ = 3 , tt
  module E₅ = Layer P5 40 using (fundamental; Idx)
  i₅ : E₅.Idx
  i₅ = 3 , tt
  module E₆ = Layer P6 39 using (fundamental; Idx)
  i₆ : E₆.Idx
  i₆ = 3 , tt

module Over (t : T₁₂) where
  open StableTimeline.Over t
  a₂ = ST.∣ o₂ i₂ ∣₂
  module L₂ = C₂.Axis i₂
  a₃ = ST.∣ o₃ i₃ ∣₂
  module L₃ = C₃.Axis i₃
  a₄ = ST.∣ o₄ i₄ ∣₂
  module L₄ = C₄.Axis i₄
  a₅ = ST.∣ o₅ i₅ ∣₂
  module L₅ = C₅.Axis i₅
  a₆ = ST.∣ o₆ i₆ ∣₂
  module L₆ = C₆.Axis i₆

  private
    module M₂ = Track.Coordinate P2 42 X₂ o₂ i₂ using (hit; step)
    module M₄ = Track.Coordinate P4 40 X₄ o₄ i₄ using (hit; step)
    module M₅ = Track.Coordinate P5 39 X₅ o₅ i₅ using (hit; step)

  abstract
    hit₂ : isSurjective (B₂.F.A→B 59) → A.Hit X₂ a₂
    hit₂ = M₂.hit

    step₂ : H.Step {X₂} {X₃} (B₂.proj 59) a₂ a₃
    step₂ = M₂.step a₃ (R₃′.boundary i₃) (R₃′.incidence (snd t₃) i₃) λ z →
      Cell.AtLayer.Along.leading P2 42 17 A.twice z (6 # (1 ∷ [])) (tail (R3 5)) tt
        ∙ One.natural z 60 (E₂.fundamental 6)

    hit₄ : isSurjective (B₄.F.A→B 59) → A.Hit X₄ a₄
    hit₄ = M₄.hit

    step₄ : H.Step {X₄} {X₅} (B₄.proj 59) a₄ a₅
    step₄ = M₄.step a₅ (R₅′.boundary i₅) (R₅′.incidence (snd t₅) i₅) λ z →
      Cell.AtLayer.Along.leading P4 40 19 A.twice z (3 # (1 ∷ [])) (tail (R5 3)) tt
        ∙ One.natural z 60 (E₄.fundamental 3)

    hit₅ : isSurjective (B₅.F.A→B 59) → A.Hit X₅ a₅
    hit₅ = M₅.hit

    step₅ : H.Step {X₅} {X₆} (B₅.proj 59) a₅ a₆
    step₅ = M₅.step a₆ (R₆′.boundary i₆) (R₆′.incidence (snd t₆) i₆) λ z →
      Cell.AtLayer.Along.leading P5 39 20 A.twice z (3 # (1 ∷ [])) (tail (R6 3)) tt
        ∙ One.natural z 60 (E₅.fundamental 3)

    invisible₂ : (x : π' 60 X₂) → isInKer (B₁.proj 59) x → isInKer L₂.r x
    invisible₂ = SphericalBoundary.At.on-kernel 59 B₁.S.q a₂ (R₂′.boundary i₂)
      (R₂′.incidence (snd t₂) i₂)
      (RestrictRow.AtLayer.on-sphere P1 43 16 (R2 6) tt)

    invisible₃ : (x : π' 60 X₃) → isInKer (B₂.proj 59) x → isInKer L₃.r x
    invisible₃ = SphericalBoundary.At.on-kernel 59 B₂.S.q a₃ (R₃′.boundary i₃)
      (R₃′.incidence (snd t₃) i₃)
      (RestrictRow.AtLayer.on-sphere P2 42 17 (R3 5) tt)

    invisible₄ : (x : π' 60 X₄) → isInKer (B₃.proj 59) x → isInKer L₄.r x
    invisible₄ = SphericalBoundary.At.on-kernel 59 B₃.S.q a₄ (R₄′.boundary i₄)
      (R₄′.incidence (snd t₄) i₄)
      (RestrictRow.AtLayer.on-sphere P3 41 18 (R4 3) tt)

    invisible₅ : (x : π' 60 X₅) → isInKer (B₄.proj 59) x → isInKer L₅.r x
    invisible₅ = SphericalBoundary.At.on-kernel 59 B₄.S.q a₅ (R₅′.boundary i₅)
      (R₅′.incidence (snd t₅) i₅)
      (RestrictRow.AtLayer.on-sphere P4 40 19 (R5 3) tt)

    invisible₆ : (x : π' 60 X₆) → isInKer (B₅.proj 59) x → isInKer L₆.r x
    invisible₆ = SphericalBoundary.At.on-kernel 59 B₅.S.q a₆ (R₆′.boundary i₆)
      (R₆′.incidence (snd t₆) i₆)
      (RestrictRow.AtLayer.on-sphere P5 39 20 (R6 3) tt)
