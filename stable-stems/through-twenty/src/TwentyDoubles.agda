{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyDoubles where

-- The first squares on the lines g and h₀g give two
-- successive detected doubles in the twentieth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List using ([]; _∷_)
import Cubical.HITs.SetTruncation as ST
open import SteenrodChains using (_#_; Chain)
open import FreeSteenrodLayer using (module Layer)
open import AdamsDoubleReadout using (module At)
import TowerDoubleLift as Track
import TwoCellOperations as Cell
import FirstSquare as One
open import StableProfiles
open import StableTower
import StableTimeline

private
  module A = At 64 using (S; Hit; Reads; twice)
  module H = Track.At 64 using (Step)
  tail : Chain → Chain
  tail [] = []
  tail (_ ∷ z) = z
  module E₄ = Layer P4 41 using (fundamental; Idx)
  i₄ : E₄.Idx
  i₄ = 8 , tt
  module E₅ = Layer P5 40 using (fundamental; Idx)
  i₅ : E₅.Idx
  i₅ = 8 , tt
  module E₆ = Layer P6 39 using (fundamental; Idx)
  i₆ : E₆.Idx
  i₆ = 7 , tt

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₆; t₅; X₄; o₄; module B₄; X₅; o₅; module B₅; module R₅′; X₆; o₆; module R₆′)
  a₄ = ST.∣ o₄ i₄ ∣₂
  a₅ = ST.∣ o₅ i₅ ∣₂
  a₆ = ST.∣ o₆ i₆ ∣₂
  private
    module M₄ = Track.Coordinate P4 40 X₄ o₄ i₄ using (step)
    module M₅ = Track.Coordinate P5 39 X₅ o₅ i₅ using (step)
  abstract
    step₄ : H.Step {X₄} {X₅} (B₄.proj 65) a₄ a₅
    step₄ = M₄.step a₅ (R₅′.boundary i₅) (R₅′.incidence (snd t₅) i₅) λ z →
      Cell.AtLayer.Along.leading P4 40 25 A.twice z (8 # (1 ∷ [])) (tail (R5 8)) tt
        ∙ One.natural z 66 (E₄.fundamental 8)

    step₅ : H.Step {X₅} {X₆} (B₅.proj 65) a₅ a₆
    step₅ = M₅.step a₆ (R₆′.boundary i₆) (R₆′.incidence (snd t₆) i₆) λ z →
      Cell.AtLayer.Along.leading P5 39 26 A.twice z (8 # (1 ∷ [])) (tail (R6 7)) tt
        ∙ One.natural z 66 (E₅.fundamental 8)
