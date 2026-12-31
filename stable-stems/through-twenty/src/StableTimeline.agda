{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StableTimeline where

-- Projections, incidence maps and terminal subtowers of a single
-- realization of the sphere tower. All degrees use the same lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import BinaryTowerLES using (V; module Op; module Observation)
import TowerCoordinates as Coordinates
import ObservationExact as Exact
open import StableProfiles
open import StableTower
import StableDivision

module Over (t₁₂ : T₁₂) where
  t₁₁ : T₁₁
  t₁₁ = fst t₁₂
  t₁₀ : T₁₀
  t₁₀ = fst t₁₁
  t₉ : T₉
  t₉ = fst t₁₀
  t₈ : T₈
  t₈ = fst t₉
  t₇ : T₇
  t₇ = fst t₈
  t₆ : T₆
  t₆ = fst t₇
  t₅ : T₅
  t₅ = fst t₆
  t₄ : T₄
  t₄ = fst t₅
  t₃ : T₃
  t₃ = fst t₄
  t₂ : T₂
  t₂ = fst t₃
  t₁ : T₁
  t₁ = fst t₂
  t₀ : T₀
  t₀ = fst t₁

  X₀ : Pointed₀
  X₀ = fst (x₀ t₀)
  o₀ = fst (snd (x₀ t₀))
  module B₀ = Observation P0 45 X₀ o₀
  module C₀ = Coordinates.At P0 45 X₀ o₀
  module D₀ = Exact.At P0 45 X₀ o₀

  X₁ : Pointed₀
  X₁ = fst (x₁ t₁)
  o₁ = fst (snd (x₁ t₁))
  module B₁ = Observation P1 44 X₁ o₁
  module C₁ = Coordinates.At P1 44 X₁ o₁
  module D₁ = Exact.At P1 44 X₁ o₁
  module R₁′ = Step₁.M.B (x₀ t₀) using (incidence; boundary)

  X₂ : Pointed₀
  X₂ = fst (x₂ t₂)
  o₂ = fst (snd (x₂ t₂))
  module B₂ = Observation P2 43 X₂ o₂
  module C₂ = Coordinates.At P2 43 X₂ o₂
  module D₂ = Exact.At P2 43 X₂ o₂
  module R₂′ = Step₂.M.B (x₁ t₁) using (incidence; boundary)

  X₃ : Pointed₀
  X₃ = fst (x₃ t₃)
  o₃ = fst (snd (x₃ t₃))
  module B₃ = Observation P3 42 X₃ o₃
  module C₃ = Coordinates.At P3 42 X₃ o₃
  module D₃ = Exact.At P3 42 X₃ o₃
  module R₃′ = Step₃.M.B (x₂ t₂) using (incidence; boundary)

  X₄ : Pointed₀
  X₄ = fst (x₄ t₄)
  o₄ = fst (snd (x₄ t₄))
  module B₄ = Observation P4 41 X₄ o₄
  module C₄ = Coordinates.At P4 41 X₄ o₄
  module D₄ = Exact.At P4 41 X₄ o₄
  module R₄′ = Step₄.M.B (x₃ t₃) using (incidence; boundary)

  X₅ : Pointed₀
  X₅ = fst (x₅ t₅)
  o₅ = fst (snd (x₅ t₅))
  module B₅ = Observation P5 40 X₅ o₅
  module C₅ = Coordinates.At P5 40 X₅ o₅
  module D₅ = Exact.At P5 40 X₅ o₅
  module R₅′ = Step₅.M.B (x₄ t₄) using (incidence; boundary)

  X₆ : Pointed₀
  X₆ = fst (x₆ t₆)
  o₆ = fst (snd (x₆ t₆))
  module B₆ = Observation P6 39 X₆ o₆
  module C₆ = Coordinates.At P6 39 X₆ o₆
  module D₆ = Exact.At P6 39 X₆ o₆
  module R₆′ = Step₆.M.B (x₅ t₅) using (incidence; boundary)

  X₇ : Pointed₀
  X₇ = fst (x₇ t₇)
  o₇ = fst (snd (x₇ t₇))
  module B₇ = Observation P7 38 X₇ o₇
  module C₇ = Coordinates.At P7 38 X₇ o₇
  module D₇ = Exact.At P7 38 X₇ o₇
  module R₇′ = Step₇.M.B (x₆ t₆) using (incidence; boundary)

  X₈ : Pointed₀
  X₈ = fst (x₈ t₈)
  o₈ = fst (snd (x₈ t₈))
  module B₈ = Observation P8 37 X₈ o₈
  module C₈ = Coordinates.At P8 37 X₈ o₈
  module D₈ = Exact.At P8 37 X₈ o₈
  module R₈′ = Step₈.M.B (x₇ t₇) using (incidence; boundary)

  X₉ : Pointed₀
  X₉ = fst (x₉ t₉)
  o₉ = fst (snd (x₉ t₉))
  module B₉ = Observation P9 36 X₉ o₉
  module C₉ = Coordinates.At P9 36 X₉ o₉

  X₁₀ : Pointed₀
  X₁₀ = fst (x₁₀ t₁₀)
  o₁₀ = fst (snd (x₁₀ t₁₀))
  module B₁₀ = Observation P10 35 X₁₀ o₁₀
  module C₁₀ = Coordinates.At P10 35 X₁₀ o₁₀

  X₁₁ : Pointed₀
  X₁₁ = fst (x₁₁ t₁₁)
  o₁₁ = fst (snd (x₁₁ t₁₁))
  module B₁₁ = Observation P11 34 X₁₁ o₁₁
  module C₁₁ = Coordinates.At P11 34 X₁₁ o₁₁

  X₁₂ : Pointed₀
  X₁₂ = fst (x₁₂ t₁₂)

  abstract
    h₁₂ : Op.Halves (V 58 X₁₂)
    h₁₂ = StableDivision.positive t₁₂ 12 (7 , refl)
    h₁₁ : Op.Halves (V 58 X₁₁)
    h₁₁ = B₁₁.div 58 (C₁₁.absent 58 tt) h₁₂
    h₁₀ : Op.Halves (V 58 X₁₀)
    h₁₀ = B₁₀.div 58 (C₁₀.absent 58 tt) h₁₁
    h₉ : Op.Halves (V 58 X₉)
    h₉ = B₉.div 58 (C₉.absent 58 tt) h₁₀
    h₈ : Op.Halves (V 58 X₈)
    h₈ = B₈.div 58 (C₈.absent 58 tt) h₉
    h₇ : Op.Halves (V 58 X₇)
    h₇ = B₇.div 58 (C₇.absent 58 tt) h₈
    h₆ : Op.Halves (V 58 X₆)
    h₆ = B₆.div 58 (C₆.absent 58 tt) h₇
    h₅ : Op.Halves (V 58 X₅)
    h₅ = B₅.div 58 (C₅.absent 58 tt) h₆
    h₄ : Op.Halves (V 58 X₄)
    h₄ = B₄.div 58 (C₄.absent 58 tt) h₅
    h₃ : Op.Halves (V 58 X₃)
    h₃ = B₃.div 58 (C₃.absent 58 tt) h₄
    h₂ : Op.Halves (V 58 X₂)
    h₂ = B₂.div 58 (C₂.absent 58 tt) h₃
    h₁ : Op.Halves (V 58 X₁)
    h₁ = B₁.div 58 (C₁.absent 58 tt) h₂

    u₁₂ : Op.Halves (V 59 X₁₂)
    u₁₂ = StableDivision.positive t₁₂ 13 (6 , refl)
    u₁₁ : Op.Halves (V 59 X₁₁)
    u₁₁ = B₁₁.div 59 (C₁₁.absent 59 tt) u₁₂
    u₁₀ : Op.Halves (V 59 X₁₀)
    u₁₀ = B₁₀.div 59 (C₁₀.absent 59 tt) u₁₁
    u₉ : Op.Halves (V 59 X₉)
    u₉ = B₉.div 59 (C₉.absent 59 tt) u₁₀
    u₈ : Op.Halves (V 59 X₈)
    u₈ = B₈.div 59 (C₈.absent 59 tt) u₉
    u₇ : Op.Halves (V 59 X₇)
    u₇ = B₇.div 59 (C₇.absent 59 tt) u₈

    v₁₂ : Op.Halves (V 60 X₁₂)
    v₁₂ = StableDivision.positive t₁₂ 14 (5 , refl)
    v₁₁ : Op.Halves (V 60 X₁₁)
    v₁₁ = B₁₁.div 60 (C₁₁.absent 60 tt) v₁₂
    v₁₀ : Op.Halves (V 60 X₁₀)
    v₁₀ = B₁₀.div 60 (C₁₀.absent 60 tt) v₁₁
    v₉ : Op.Halves (V 60 X₉)
    v₉ = B₉.div 60 (C₉.absent 60 tt) v₁₀

  module From (odd₀ : Op.Odd (V 58 X₀)) where
    abstract
      odd₁ : Op.Odd (V 58 X₁)
      odd₁ = B₀.odd 58 odd₀ h₁
      odd₂ : Op.Odd (V 58 X₂)
      odd₂ = B₁.odd 58 odd₁ h₂
      odd₃ : Op.Odd (V 58 X₃)
      odd₃ = B₂.odd 58 odd₂ h₃
      odd₄ : Op.Odd (V 58 X₄)
      odd₄ = B₃.odd 58 odd₃ h₄
      odd₅ : Op.Odd (V 58 X₅)
      odd₅ = B₄.odd 58 odd₄ h₅
      odd₆ : Op.Odd (V 58 X₆)
      odd₆ = B₅.odd 58 odd₅ h₆
      odd₇ : Op.Odd (V 58 X₇)
      odd₇ = B₆.odd 58 odd₆ h₇
      onto₂ : isSurjective (B₂.F.A→B 59)
      onto₂ = B₂.realizes 58 odd₃
      onto₃ : isSurjective (B₃.F.A→B 59)
      onto₃ = B₃.realizes 58 odd₄
      onto₄ : isSurjective (B₄.F.A→B 59)
      onto₄ = B₄.realizes 58 odd₅
      onto₅ : isSurjective (B₅.F.A→B 59)
      onto₅ = B₅.realizes 58 odd₆
      onto₆ : isSurjective (B₆.F.A→B 59)
      onto₆ = B₆.realizes 58 odd₇

-- Every terminal segment ends at X₁₂. Remembering this identification
-- lets the same divisibility theorem apply at any starting filtration.
module Suffix (t : T₁₂) where
  open import TowerEstimate using (EndsAt; attach; end)
  open Over t using
    (X₀; X₁; X₂; X₃; X₄; X₅; X₆; X₇; X₈; X₉; X₁₀; X₁₁; X₁₂;
     o₀; o₁; o₂; o₃; o₄; o₅; o₆; o₇; o₈; o₉; o₁₀; o₁₁)

  tower₁₂ : EndsAt X₁₂ X₁₂
  tower₁₂ = end , refl
  tower₁₁ : EndsAt X₁₁ X₁₂
  tower₁₁ = attach P11 34 o₁₁ tower₁₂
  tower₁₀ : EndsAt X₁₀ X₁₂
  tower₁₀ = attach P10 35 o₁₀ tower₁₁
  tower₉ : EndsAt X₉ X₁₂
  tower₉ = attach P9 36 o₉ tower₁₀
  tower₈ : EndsAt X₈ X₁₂
  tower₈ = attach P8 37 o₈ tower₉
  tower₇ : EndsAt X₇ X₁₂
  tower₇ = attach P7 38 o₇ tower₈
  tower₆ : EndsAt X₆ X₁₂
  tower₆ = attach P6 39 o₆ tower₇
  tower₅ : EndsAt X₅ X₁₂
  tower₅ = attach P5 40 o₅ tower₆
  tower₄ : EndsAt X₄ X₁₂
  tower₄ = attach P4 41 o₄ tower₅
  tower₃ : EndsAt X₃ X₁₂
  tower₃ = attach P3 42 o₃ tower₄
  tower₂ : EndsAt X₂ X₁₂
  tower₂ = attach P2 43 o₂ tower₃
  tower₁ : EndsAt X₁ X₁₂
  tower₁ = attach P1 44 o₁ tower₂
  tower₀ : EndsAt X₀ X₁₂
  tower₀ = attach P0 45 o₀ tower₁
