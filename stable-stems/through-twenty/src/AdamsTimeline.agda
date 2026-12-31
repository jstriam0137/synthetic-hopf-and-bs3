{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsTimeline where

-- Name the projections once. At degree 45 no layer has an
-- observation, so halving descends from stage eight. In the other
-- direction, absence of elements of order two propagates from S³².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import BinaryTowerLES using (V; module Op; module Observation)
import TowerCoordinates as Coordinates
open import AdamsProfiles
open import AdamsEight
open import AdamsDivision using (degree45)

module Over (t₈ : T₈) where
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
  module B₀ = Observation P0 31 X₀ o₀ using (proj; div; odd; realizes; module F; module S)
  module C₀ = Coordinates.At P0 31 X₀ o₀ using (absent; all; module Axis)

  X₁ : Pointed₀
  X₁ = fst (x₁ t₁)
  o₁ = fst (snd (x₁ t₁))
  module B₁ = Observation P1 30 X₁ o₁ using (proj; div; odd; realizes; module F; module S)
  module C₁ = Coordinates.At P1 30 X₁ o₁ using (absent; all; module Axis)

  X₂ : Pointed₀
  X₂ = fst (x₂ t₂)
  o₂ = fst (snd (x₂ t₂))
  module B₂ = Observation P2 29 X₂ o₂ using (proj; div; odd; realizes; module F; module S)
  module C₂ = Coordinates.At P2 29 X₂ o₂ using (absent; all; module Axis)

  X₃ : Pointed₀
  X₃ = fst (x₃ t₃)
  o₃ = fst (snd (x₃ t₃))
  module B₃ = Observation P3 28 X₃ o₃ using (proj; div; odd; realizes; module F; module S)
  module C₃ = Coordinates.At P3 28 X₃ o₃ using (absent; all; module Axis)

  X₄ : Pointed₀
  X₄ = fst (x₄ t₄)
  o₄ = fst (snd (x₄ t₄))
  module B₄ = Observation P4 27 X₄ o₄ using (proj; div; odd; realizes; module F; module S)
  module C₄ = Coordinates.At P4 27 X₄ o₄ using (absent; all; module Axis)

  X₅ : Pointed₀
  X₅ = fst (x₅ t₅)
  o₅ = fst (snd (x₅ t₅))
  module B₅ = Observation P5 26 X₅ o₅ using (proj; div; odd; realizes; module F; module S)
  private module C₅ = Coordinates.At P5 26 X₅ o₅ using (absent; all; module Axis)

  X₆ : Pointed₀
  X₆ = fst (x₆ t₆)
  o₆ = fst (snd (x₆ t₆))
  module B₆ = Observation P6 25 X₆ o₆ using (proj; div; odd; realizes; module F; module S)
  module C₆ = Coordinates.At P6 25 X₆ o₆ using (absent; all; module Axis)

  X₇ : Pointed₀
  X₇ = fst (x₇ t₇)
  o₇ = fst (snd (x₇ t₇))
  module B₇ = Observation P7 24 X₇ o₇ using (proj; div; odd; realizes; module F; module S)
  module C₇ = Coordinates.At P7 24 X₇ o₇ using (absent; all; module Axis)

  X₈ : Pointed₀
  X₈ = fst (x₈ t₈)

  abstract
    h₈ : Op.Halves (V 44 X₈)
    h₈ = degree45 t₈
    h₇ : Op.Halves (V 44 X₇)
    h₇ = B₇.div 44 (C₇.absent 44 tt) h₈
    h₆ : Op.Halves (V 44 X₆)
    h₆ = B₆.div 44 (C₆.absent 44 tt) h₇
    h₅ : Op.Halves (V 44 X₅)
    h₅ = B₅.div 44 (C₅.absent 44 tt) h₆
    h₄ : Op.Halves (V 44 X₄)
    h₄ = B₄.div 44 (C₄.absent 44 tt) h₅
    h₃ : Op.Halves (V 44 X₃)
    h₃ = B₃.div 44 (C₃.absent 44 tt) h₄
    h₂ : Op.Halves (V 44 X₂)
    h₂ = B₂.div 44 (C₂.absent 44 tt) h₃
    h₁ : Op.Halves (V 44 X₁)
    h₁ = B₁.div 44 (C₁.absent 44 tt) h₂

  module From (odd₀ : Op.Odd (V 44 X₀)) where
    abstract
      odd₁ : Op.Odd (V 44 X₁)
      odd₁ = B₀.odd 44 odd₀ h₁
      odd₂ : Op.Odd (V 44 X₂)
      odd₂ = B₁.odd 44 odd₁ h₂
      odd₃ : Op.Odd (V 44 X₃)
      odd₃ = B₂.odd 44 odd₂ h₃
      odd₄ : Op.Odd (V 44 X₄)
      odd₄ = B₃.odd 44 odd₃ h₄
      odd₅ : Op.Odd (V 44 X₅)
      odd₅ = B₄.odd 44 odd₄ h₅

      realizes : isSurjective (B₄.F.A→B 45)
      realizes = B₄.realizes 44 odd₅
