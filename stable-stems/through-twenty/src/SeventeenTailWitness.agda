{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenTailWitness where

-- A reading at filtration eight is outside the last filtration.
-- A reading at filtration nine gives a nonzero class of that line.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import StableTower
open import StableProfiles
import StableTimeline

private module SeventeenTailAxes where
  -- The two last possible readings in stem 17 are both realized.
  -- In each case the obstruction in stem 16 is 2-torsion and divisible
  -- by arbitrarily high powers of two.
  open import Cubical.Algebra.Group.Morphisms using (isInjective)
  open import BinaryTowerLES using (V; module Op)
  open import AdamsDoubleReadout using (module At)
  import ObservationExact
  import TowerPrimary
  import StableDivision
  import TowerDoubleLift as Track
  import LateObservation

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (X₈; o₈; module B₈; module C₈; module D₈; X₉; o₉; module B₉; module C₉;
       X₁₀; module B₁₀; module C₁₀; X₁₁; module B₁₁; module C₁₁)
    module A = At 61 using (Hit)
    a₈ = ST.∣ o₈ (2 , tt) ∣₂
    a₉ = ST.∣ o₉ (1 , tt) ∣₂
    module L₈ = C₈.Axis (2 , tt)
    module L₉ = C₉.Axis (1 , tt)

    private
      module D₉ = ObservationExact.At P9 36 X₉ o₉ using (realizes)
      module M₈ = Track.Coordinate P8 36 X₈ o₈ (2 , tt) using (hit)
      module M₉ = Track.Coordinate P9 35 X₉ o₉ (1 , tt) using (hit)
      abstract
        d₁₁ : Op.Halves (V 61 X₁₁)
        d₁₁ = B₁₁.div 61 (C₁₁.absent 61 tt) (StableDivision.positive t 15 (4 , refl))
        d₁₀ : Op.Halves (V 61 X₁₀)
        d₁₀ = B₁₀.div 61 (C₁₀.absent 61 tt) d₁₁

    abstract
      injects₈ : isInjective (B₈.proj 61)
      injects₈ x e = LateObservation.At.cancel (B₉.proj 61) d₁₀
        (TowerPrimary.reduced-at (StableTimeline.Suffix.tower₉ t) 60 (StableDivision.odd t 15 (3 , refl))) x
        (B₈.kernel 61 x e) (C₉.all 61 tt x)

      injects₉ : isInjective (B₉.proj 61)
      injects₉ x e = LateObservation.At.cancel (B₁₀.proj 61) d₁₁
        (TowerPrimary.reduced-at (StableTimeline.Suffix.tower₁₀ t) 60 (StableDivision.odd t 15 (3 , refl))) x
        (B₉.kernel 61 x e) (C₁₀.all 61 tt x)

      hit₈ : A.Hit X₈ a₈
      hit₈ = M₈.hit (D₈.realizes 61 injects₈)

      hit₉ : A.Hit X₉ a₉
      hit₉ = M₉.hit (D₉.realizes 61 injects₉)

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import KappaNuSphere using (Y)
import BinaryCoordinate
import SixteenSource

import SeventeenTailInjection
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₉; t₈; module B₆; module B₇; X₈; o₈; module B₈; module D₈; X₉; o₉)
  open SeventeenTailInjection.Over t using (f₆; f₈; f₉; mono₈; mono₉)
  open SeventeenTailAxes.Over t using (module L₈; module L₉; hit₈; hit₉)
  private
    module R = BinaryCoordinate.On 62 P8 37 X₈ o₈ (o₈ (2 , tt)) (D₈.null (2 , tt)) using (next; r)
    s = SixteenSource.Over.source t

  Eighth : fst Y → Type
  Eighth z = T.∥ Σ[ v ∈ π' 63 X₈ ] (¬ isInKer L₈.r v) × (fst f₈ v ≡ z) ∥₁

  Ninth : fst Y → Type
  Ninth w = T.∥ Σ[ v ∈ π' 63 X₉ ] (¬ isInKer L₉.r v) × (fst f₉ v ≡ w) ∥₁

  abstract
    first : T.∥ Σ[ z ∈ fst Y ] Eighth z ∥₁
    first = T.map (λ { (v , nz) → fst f₈ ∣ v ∣₂ , T.∣ ∣ v ∣₂ , nz , refl ∣₁ }) hit₈

    second : T.∥ Σ[ w ∈ fst Y ] Ninth w ∥₁
    second = T.map (λ { (v , nz) → fst f₉ ∣ v ∣₂ , T.∣ ∣ v ∣₂ , nz , refl ∣₁ }) hit₉

    before : (z : fst Y) → Eighth z → isInIm f₆ z
    before z = T.map (λ { (v , nz , e) → fst (B₆.proj 62) (fst (B₇.proj 62) v) , e })

    outside : (z : fst Y) → Eighth z → (x : π' 63 X₉) → ¬ (z ≡ fst f₉ x)
    outside z h x p = T.rec Empty.isProp⊥ (λ { (v , nz , e) →
      nz (cong (fst R.r) (isInjective→isMono f₈ (mono₈ s)
        {x = v} {y = fst (B₈.proj 62) x} (e ∙ p)) ∙ R.next x) }) h

    inside : (w : fst Y) → Ninth w → isInIm f₉ w
    inside w = T.map (λ { (v , nz , e) → v , e })

    live : (w : fst Y) → Ninth w → ¬ (w ≡ 1π' 63)
    live w h p = T.rec Empty.isProp⊥ (λ { (v , nz , e) →
      nz (cong (fst L₉.r) (mono₉ s v (e ∙ p)) ∙ pres1 (snd L₉.r)) }) h
