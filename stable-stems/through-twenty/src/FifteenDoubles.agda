{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenDoubles where

-- The Sq¹ terms along the degree-61 observations, and the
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
  module A = At 59 using (S; Hit; Reads; twice)
  module H = Track.At 59 using (Step)
  tail : Chain → Chain
  tail [] = []
  tail (_ ∷ z) = z
  module E₄ = Layer P4 41 using (fundamental; Idx)
  i₄ : E₄.Idx
  i₄ = 4 , tt
  module E₅ = Layer P5 40 using (fundamental; Idx)
  i₅ : E₅.Idx
  i₅ = 4 , tt
  module E₆ = Layer P6 39 using (fundamental; Idx)
  i₆ : E₆.Idx
  i₆ = 4 , tt
  module E₇ = Layer P7 38 using (fundamental; Idx)
  i₇ : E₇.Idx
  i₇ = 2 , tt
  module E₈ = Layer P8 37 using (fundamental; Idx)
  i₈ : E₈.Idx
  i₈ = 1 , tt

module Over (t : T₁₂) where
  open StableTimeline.Over t
  a₄ = ST.∣ o₄ i₄ ∣₂
  module L₄ = C₄.Axis i₄ using (r)
  a₅ = ST.∣ o₅ i₅ ∣₂
  module L₅ = C₅.Axis i₅ using (r)
  a₆ = ST.∣ o₆ i₆ ∣₂
  module L₆ = C₆.Axis i₆ using (r)
  a₇ = ST.∣ o₇ i₇ ∣₂
  module L₇ = C₇.Axis i₇ using (r)
  a₈ = ST.∣ o₈ i₈ ∣₂
  module L₈ = C₈.Axis i₈

  private
    module M₄ = Track.Coordinate P4 40 X₄ o₄ i₄ using (hit; step)
    module M₅ = Track.Coordinate P5 39 X₅ o₅ i₅ using (hit; step)
    module M₆ = Track.Coordinate P6 38 X₆ o₆ i₆ using (hit; step)
    module M₇ = Track.Coordinate P7 37 X₇ o₇ i₇ using (hit; step)

  abstract
    hit₄ : isSurjective (B₄.F.A→B 60) → A.Hit X₄ a₄
    hit₄ = M₄.hit

    step₄ : H.Step {X₄} {X₅} (B₄.proj 60) a₄ a₅
    step₄ = M₄.step a₅ (R₅′.boundary i₅) (R₅′.incidence (snd t₅) i₅) λ z →
      Cell.AtLayer.Along.leading P4 40 20 A.twice z (4 # (1 ∷ [])) (tail (R5 4)) tt
        ∙ One.natural z 61 (E₄.fundamental 4)

    hit₅ : isSurjective (B₅.F.A→B 60) → A.Hit X₅ a₅
    hit₅ = M₅.hit

    step₅ : H.Step {X₅} {X₆} (B₅.proj 60) a₅ a₆
    step₅ = M₅.step a₆ (R₆′.boundary i₆) (R₆′.incidence (snd t₆) i₆) λ z →
      Cell.AtLayer.Along.leading P5 39 21 A.twice z (4 # (1 ∷ [])) (tail (R6 4)) tt
        ∙ One.natural z 61 (E₅.fundamental 4)

    hit₆ : isSurjective (B₆.F.A→B 60) → A.Hit X₆ a₆
    hit₆ = M₆.hit

    step₆ : H.Step {X₆} {X₇} (B₆.proj 60) a₆ a₇
    step₆ = M₆.step a₇ (R₇′.boundary i₇) (R₇′.incidence (snd t₇) i₇) λ z →
      Cell.AtLayer.Along.leading P6 38 22 A.twice z (4 # (1 ∷ [])) (tail (R7 2)) tt
        ∙ One.natural z 61 (E₆.fundamental 4)

    hit₇ : isSurjective (B₇.F.A→B 60) → A.Hit X₇ a₇
    hit₇ = M₇.hit

    step₇ : H.Step {X₇} {X₈} (B₇.proj 60) a₇ a₈
    step₇ = M₇.step a₈ (R₈′.boundary i₈) (R₈′.incidence (snd t₈) i₈) λ z →
      Cell.AtLayer.Along.leading P7 37 23 A.twice z (2 # (1 ∷ [])) (tail (R8 1)) tt
        ∙ One.natural z 61 (E₇.fundamental 2)

    invisible₄ : (x : π' 61 X₄) → isInKer (B₃.proj 60) x → isInKer L₄.r x
    invisible₄ = SphericalBoundary.At.on-kernel 60 B₃.S.q a₄ (R₄′.boundary i₄)
      (R₄′.incidence (snd t₄) i₄)
      (RestrictRow.AtLayer.on-sphere P3 41 19 (R4 4) tt)

    invisible₅ : (x : π' 61 X₅) → isInKer (B₄.proj 60) x → isInKer L₅.r x
    invisible₅ = SphericalBoundary.At.on-kernel 60 B₄.S.q a₅ (R₅′.boundary i₅)
      (R₅′.incidence (snd t₅) i₅)
      (RestrictRow.AtLayer.on-sphere P4 40 20 (R5 4) tt)

    invisible₆ : (x : π' 61 X₆) → isInKer (B₅.proj 60) x → isInKer L₆.r x
    invisible₆ = SphericalBoundary.At.on-kernel 60 B₅.S.q a₆ (R₆′.boundary i₆)
      (R₆′.incidence (snd t₆) i₆)
      (RestrictRow.AtLayer.on-sphere P5 39 21 (R6 4) tt)

    invisible₇ : (x : π' 61 X₇) → isInKer (B₆.proj 60) x → isInKer L₇.r x
    invisible₇ = SphericalBoundary.At.on-kernel 60 B₆.S.q a₇ (R₇′.boundary i₇)
      (R₇′.incidence (snd t₇) i₇)
      (RestrictRow.AtLayer.on-sphere P6 38 22 (R7 2) tt)

    invisible₈ : (x : π' 61 X₈) → isInKer (B₇.proj 60) x → isInKer L₈.r x
    invisible₈ = SphericalBoundary.At.on-kernel 60 B₇.S.q a₈ (R₈′.boundary i₈)
      (R₈′.incidence (snd t₈) i₈)
      (RestrictRow.AtLayer.on-sphere P7 37 23 (R8 1) tt)
