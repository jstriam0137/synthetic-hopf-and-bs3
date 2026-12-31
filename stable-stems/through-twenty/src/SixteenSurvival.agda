{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenSurvival where

-- Comparing the filtration-two and filtration-seven observations.
-- The latter has order two on the sphere and is nonzero even
-- though the projection at stage four has a nonzero kernel.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import StableProfiles
open import StableTower
import StableTimeline
import StableDivision

private module SixteenLate where
  -- The reading in bidegree (7,23) is realized. An element in the
  -- preceding kernel is invisible in bidegree (8,23), so comes from
  -- a 2-divisible stage and is killed by 2. Hence it vanishes.
  open import Cubical.Algebra.Group.Morphisms using (isInjective)
  open import BinaryTowerLES using (V)
  open import AdamsDoubleReadout using (module At)
  import TowerPrimary
  import TowerDoubleLift as Track
  import FifteenDoubles
  import LateObservation

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (X₇; o₇; module B₇; module C₇; module D₇; module B₈; v₉)
    module A = At 60 using (Hit)
    a₇ = ST.∣ o₇ (3 , tt) ∣₂
    module L₇ = C₇.Axis (3 , tt)
    private
      module F = FifteenDoubles.Over t using (invisible₈; module L₈)
      module M = Track.Coordinate P7 37 X₇ o₇ (3 , tt) using (hit)

    abstract
      injects : isInjective (B₇.proj 60)
      injects x e = LateObservation.At.cancel (B₈.proj 60) v₉
        (TowerPrimary.reduced-at (StableTimeline.Suffix.tower₈ t) 59 (StableDivision.odd t 14 (4 , refl))) x
        (B₇.kernel 60 x e) (F.L₈.kernel tt x (F.invisible₈ x e))

      hit : A.Hit X₇ a₇
      hit = M.hit (D₇.realizes 60 injects)

open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (isPropIsInjective; isInjective→isMono)
open import BinaryTowerLES using (V; module Op)
open import TowerEstimate using (Separated)
import SixteenEstimate

import AdamsDoubleReadout as Read
import BinaryCoordinate
import DoubleMarks
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t
  open SixteenEstimate.Over t
  module L = SixteenLate.Over t
  module N = BinaryCoordinate.Positive 60 P2 43 X₂ o₂ (o₂ (8 , tt)) (D₂.null (8 , tt))
  module X = Op (V 61 X₀) using (1g; twice)
  Product = Read.At.Hit 61 X₃ ∣ o₃ (7 , tt) ∣₂
  private
    abstract
      mono₂ : isInjective f₂
      mono₂ x e = D₁.vacant 61 tt _ (D₀.vacant 61 tt _ e)

      mono₄ : Product → isInjective f₄
      mono₄ h x e = T.rec (ST.squash₂ _ _) (λ { (v , nz) →
        D₃.injects 61 (D₃.Single.onto (7 , tt) tt ∣ v ∣₂ nz) x
          (D₂.vacant 61 tt _ (mono₂ _ e)) }) h

      mono₅ : A.A.Source → isInjective (B₅.proj 61)
      mono₅ = T.rec (isPropIsInjective _) (λ { (v , nz , _) →
        D₅.injects 61 (D₅.Single.onto (6 , tt) tt ∣ v ∣₂ nz) })

      mono₆ : A.A.Source → isInjective (B₆.proj 61)
      mono₆ = T.rec (isPropIsInjective _) (λ { (v , nz , _) →
        T.rec (isPropIsInjective _) (λ { (w , hit , _) →
          D₆.injects 61 (D₆.Single.onto (6 , tt) tt ∣ w ∣₂ hit) }) (A.A.D.step₅ v nz) })

      div₈ : Op.Halves (V 61 X₈)
      div₈ = B₈.div 61 (C₈.absent 61 tt) (B₉.div 61 (C₉.absent 61 tt)
        (B₁₀.div 61 (C₁₀.absent 61 tt) (B₁₁.div 61 (C₁₁.absent 61 tt)
          (StableDivision.positive t 15 (4 , refl)))))

  abstract
    mono : A.A.Source → Product → A.M.Missing → isInjective f₇
    mono s h m x e = mono₆ s _ (mono₅ s _ (A.cancel m x (mono₄ h _ e)))

    period : Separated f₀ → (x : π' 62 X₇) → X.twice (fst f₇ x) ≡ X.1g
    period sep = DoubleMarks.Last.ends (B₇.proj 61) f₇ (D₇.doubled 60) (sep f₈ div₈)

    first : (x : π' 62 X₂) → ¬ isInKer N.r x → ¬ isInKer f₂ x
    first x h e = h (cong (fst N.r) (mono₂ _ e) ∙ pres1 (snd N.r))

    separate : (x : π' 62 X₂) → ¬ isInKer N.r x →
      (y : π' 62 X₇) → ¬ (fst f₂ x ≡ fst f₇ y)
    separate x h y e = h (cong (fst N.r) (isInjective→isMono f₂ mono₂
      {x = x} {y = fst (B₂.proj 61) z} e) ∙ N.next z)
      where
      z : π' 62 X₃
      z = fst (B₃.proj 61) (fst (B₄.proj 61) (fst A.M.f y))
