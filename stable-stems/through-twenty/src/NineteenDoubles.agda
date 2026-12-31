{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenDoubles where

-- The final three observations in stem nineteen form one tower
-- of successive doubles. Its bottom class exists because the
-- previous boundary is invisible on the last axis in stem eighteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List using ([]; _∷_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; isSurjective; isInjective)
open import BinaryTowerLES using (V; module Op)
open import SteenrodChains using (Key; _#_; Chain)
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
import StableDivision
import ObservationExact
import LateObservation
import TowerPrimary

private
  module A = At 63 using (S; Hit; Reads; twice)
  module H = Track.At 63 using (Step)
  tail : Chain → Chain
  tail [] = []
  tail (_ ∷ z) = z
  module E₉ = Layer P9 36 using (fundamental; Idx)
  i₉ : E₉.Idx
  i₉ = 2 , tt
  module E₁₀ = Layer P10 35 using (fundamental; Idx)
  i₁₀ : E₁₀.Idx
  i₁₀ = 2 , tt
  module E₁₁ = Layer P11 34 using (fundamental; Idx)
  i₁₁ : E₁₁.Idx
  i₁₁ = 1 , tt

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₁₁; t₁₀; t₉; X₉; o₉; module B₉; module C₉; X₁₀; o₁₀; module B₁₀; module C₁₀; X₁₁; o₁₁;
     module B₁₁; module C₁₁; h₂)
  a₉ = ST.∣ o₉ i₉ ∣₂
  a₁₀ = ST.∣ o₁₀ i₁₀ ∣₂
  a₁₁ = ST.∣ o₁₁ i₁₁ ∣₂
  module D₉ = ObservationExact.At P9 36 X₉ o₉
  module D₁₀ = ObservationExact.At P10 35 X₁₀ o₁₀
  module D₁₁ = ObservationExact.At P11 34 X₁₁ o₁₁
  module L₉ = C₉.Axis i₉
  module L₁₀ = C₁₀.Axis i₁₀
  module L₁₁ = C₁₁.Axis i₁₁
  private
    module R₁₀′ = Step₁₀.M.B (x₉ t₉) using (incidence; boundary)
    module R₁₁′ = Step₁₁.M.B (x₁₀ t₁₀) using (incidence; boundary)
    module M₉ = Track.Coordinate P9 35 X₉ o₉ i₉ using (hit; step)
    module M₁₀ = Track.Coordinate P10 34 X₁₀ o₁₀ i₁₀ using (step)
    module K = C₁₀.Axis (1 , tt) using (kernel; r)

  abstract
    invisible₁₀ : (x : π' 64 X₁₀) → isInKer (B₉.proj 63) x → isInKer K.r x
    invisible₁₀ = SphericalBoundary.At.on-kernel 63 B₉.S.q ST.∣ o₁₀ (1 , tt) ∣₂ (R₁₀′.boundary (1 , tt))
      (R₁₀′.incidence (snd t₁₀) (1 , tt))
      (RestrictRow.AtLayer.on-sphere P9 35 28 (R10 1) tt)

    injective₉ : isInjective (B₉.proj 63)
    injective₉ x e = LateObservation.At.cancel (B₁₀.proj 63)
      (B₁₁.div 63 (C₁₁.absent 63 tt) (StableDivision.positive t 17 (2 , refl)))
      (TowerPrimary.reduced-at (StableTimeline.Suffix.tower₁₀ t) 62 (StableDivision.odd t 17 (1 , refl))) x
      (B₉.kernel 63 x e) (K.kernel tt x (invisible₁₀ x e))

    hit : A.Hit X₉ a₉
    hit = M₉.hit (D₉.realizes 63 injective₉)

    step₉ : H.Step {X₉} {X₁₀} (B₉.proj 64) a₉ a₁₀
    step₉ = M₉.step a₁₀ (R₁₀′.boundary i₁₀) (R₁₀′.incidence (snd t₁₀) i₁₀) λ z →
      Cell.AtLayer.Along.leading P9 35 29 A.twice z (2 # (1 ∷ [])) (tail (R10 2)) tt
        ∙ One.natural z 65 (E₉.fundamental 2)

    step₁₀ : H.Step {X₁₀} {X₁₁} (B₁₀.proj 64) a₁₀ a₁₁
    step₁₀ = M₁₀.step a₁₁ (R₁₁′.boundary i₁₁) (R₁₁′.incidence (snd t₁₁) i₁₁) λ z →
      Cell.AtLayer.Along.leading P10 34 30 A.twice z (2 # (1 ∷ [])) (tail (R11 1)) tt
        ∙ One.natural z 65 (E₁₀.fundamental 2)
