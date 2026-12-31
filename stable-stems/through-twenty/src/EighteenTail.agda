{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenTail where

-- The bar-sigma lift rules out the sole early boundary into
-- filtration ten. The adjacent boundary is invisible to the
-- degree-64 observation by the formula for R₁₀[1].
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import DyadicPowers using (module Op)
open import DivisibleKernel using (Divides; module Split; module Along)
open import StableProfiles
open import StableTower
open import TowerEstimate using (Separated)
open import AdamsDoubleReadout using (module At)
open import HigherBinary using (module Stem18)
open import NuStarPrimary using (A; module P)
open import NuStarStable using (G₁₈)
open import SeparatedQuotients using (bounded)
open import DyadicPowers using (dyadic; natural)
import BarSigmaAxis
import TowerDoubleLift as Track
import StableTimeline
import StableDivision
import ObservationExact
import BinaryCoordinate
import LateObservation
import TowerPrimary
import NineteenDoubles
import EighteenEstimate
import EighteenProductBound
open ST using (∣_∣₂)

sep : Separated P.binary
sep = bounded 6 P.binary (λ x → Stem18.exponent (fst P.binary x))
private module D = Split A Stem18.L G₁₈ P.chart using (divides)
abstract
  d₀ : Divides P.binary
  d₀ = D.divides λ x → T.∣ invEq (fst Stem18.twice) x ,
    Σ≡Prop (λ _ → T.squash₁) (cong fst (secEq (fst Stem18.twice) x)) ∣₁

module AtQuotient {G : Group₀} (f : GroupHom G₁₈ G) (d : Divides f) (s : Separated f) (t : T₁₂) where
  open StableTimeline.Over t
  open EighteenEstimate.Over.In t f s public using (f₁; f₂; f₃; f₄; f₅; f₆)
  f₇ = compGroupHom (B₆.proj 63) f₆
  f₈ = compGroupHom (B₇.proj 63) f₇
  f₉ = compGroupHom (B₈.proj 63) f₈
  f₁₀ = compGroupHom (B₉.proj 63) f₉
  a₁₀ = ∣ o₁₀ (1 , tt) ∣₂
  module L₁₀ = C₁₀.Axis (1 , tt) using (r; kernel)
  private
    module D₉ = ObservationExact.At P9 36 X₉ o₉ using (doubled)
    module D₁₀ = ObservationExact.At P10 35 X₁₀ o₁₀ using (null; realizes)
    module N = BinaryCoordinate.Positive 62 P10 35 X₁₀ o₁₀ (o₁₀ (1 , tt)) (D₁₀.null (1 , tt))
      using (double)
    module M = Track.Coordinate P10 34 X₁₀ o₁₀ (1 , tt) using (hit)
    module L = EighteenProductBound.In.Tail f s t using (late; p₆)

    abstract
      d₁ : Divides f₁
      d₁ = Along.ascend (B₀.proj 63) f d (D₀.doubled 62) (D₀.vacant 63 tt)
      d₂ : Divides f₂
      d₂ = Along.ascend (B₁.proj 63) f₁ d₁ (D₁.doubled 62) (D₁.vacant 63 tt)
      d₃ : Divides f₃
      d₃ = Along.ascend (B₂.proj 63) f₂ d₂ (D₂.doubled 62) (D₂.vacant 63 tt)
      d₄ : Divides f₄
      d₄ = Along.ascend (B₃.proj 63) f₃ d₃ (D₃.doubled 62) (BarSigmaAxis.Over.mono t)
      d₅ : Divides f₅
      d₅ = Along.ascend (B₄.proj 63) f₄ d₄ (D₄.doubled 62) (D₄.vacant 63 tt)
      d₆ : Divides f₆
      d₆ = Along.ascend (B₅.proj 63) f₅ d₅ (D₅.doubled 62) (D₅.vacant 63 tt)
      d₇ : Divides f₇
      d₇ = Along.ascend (B₆.proj 63) f₆ d₆ (D₆.doubled 62) (D₆.vacant 63 tt)
      d₈ : Divides f₈
      d₈ = Along.ascend (B₇.proj 63) f₇ d₇ (D₇.doubled 62) (D₇.vacant 63 tt)
      d₉ : Divides f₉
      d₉ = Along.ascend (B₈.proj 63) f₈ d₈ (D₈.doubled 62) (D₈.vacant 63 tt)

      mono : isInjective (B₁₀.proj 62)
      mono x e = LateObservation.At.cancel (B₁₁.proj 62) (StableDivision.positive t 16 (3 , refl))
        (TowerPrimary.reduced-at (StableTimeline.Suffix.tower₁₁ t) 61 (StableDivision.odd t 16 (2 , refl))) x
        (B₁₀.kernel 62 x e) (C₁₁.all 62 tt x)

  abstract
    sees : (x : π' 64 X₁₀) → isInKer f₁₀ x → isInKer L₁₀.r x
    sees = Along.invisible (B₉.proj 63) f₉ d₉ (D₉.doubled 62) L₁₀.r
      (NineteenDoubles.Over.invisible₁₀ t) N.double

    hit : At.Hit 62 X₁₀ a₁₀
    hit = M.hit (D₁₀.realizes 62 mono)

    twice : (x : π' 64 X₁₀) → dyadic G 1 (fst f₁₀ x) ≡ Op.1g G
    twice x = sym (natural f 1 (fst L.p₆ y)) ∙ L.late y
      where
      y : π' 64 X₆
      y = fst (B₆.proj 63) (fst (B₇.proj 63) (fst (B₈.proj 63) (fst (B₉.proj 63) x)))

module Over = AtQuotient P.binary d₀ sep
