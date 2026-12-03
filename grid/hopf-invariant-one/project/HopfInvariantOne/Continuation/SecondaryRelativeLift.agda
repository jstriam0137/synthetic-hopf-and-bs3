{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SecondaryRelativeLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-compose-path)
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Continuation.SecondaryLongLift as Long
import HopfInvariantOne.Continuation.RelativeRepresentativeLift as Pair

module At (tower : TowerSix ℓ-zero) (n : ℕ) where
  private
    open TowerSix tower
    module D = Shift.Window.Differential tower n
    a = 2 + n
    low = i₁ ∘∙ i₂
    res = πAbMap a (F.pre-fiber i₁ i₂)
    proj = πAbMap a (F.projection low)
    next = πAbMap a i₃

  module On (hom : isHomogeneous (fiber∙ i₁)) (x : D.SH.Cycles .fst) where
    module L = Long.At.On tower n x

    -- This is a relative representative of the original cycle, with
    -- its absolute projection already in the image of the next arrow.
    LaterRepresentative = PT.∥ Σ[ y ∈ πAb a (fiber∙ low) .fst ]
      Σ[ v ∈ πAb a X₄ .fst ] ((res .fst y ≡ x .fst) × (proj .fst y ≡ next .fst v)) ∥₁

    choose : L.Vanishes → LaterRepresentative
    choose zero-d₂ = PT.rec PT.squash₁
      (λ { (v , p) → PT.map (λ { (y , eqs) → y , v , eqs })
        (Pair.At.On.lift-pair i₂ i₁ hom a (x .fst) (next .fst v)
          (sym (map-compose a i₂ i₃ v) ∙ p)) }) (L.lifts zero-d₂)

    private
      two = i₂ ∘∙ i₃
      three = i₁ ∘∙ two
      shorten = F.pre-fiber i₁ two
    ThreeStage = PT.∥ Σ[ z ∈ πAb a (fiber∙ three) .fst ]
      (πAbMap a shorten .fst z ≡ x .fst) ∥₁

    extends : L.Vanishes → ThreeStage
    extends zero-d₂ = PT.rec PT.squash₁ (λ { (v , p) →
      PT.map (λ { (z , short , _) → z , short })
        (Pair.At.On.lift-pair two i₁ hom a (x .fst) v p) }) (L.lifts zero-d₂)

    vanishes : ThreeStage → L.Vanishes
    vanishes witnesses = L.vanishes (PT.map (λ { (z , short) →
      πAbMap a (F.projection three) .fst z ,
        (map-compose-path a two (F.projection three) (F.projection i₁ ∘∙ shorten)
          (sym (F.pre-projection i₁ two)) z
        ∙ map-compose a (F.projection i₁) shorten z
        ∙ cong (πAbMap a (F.projection i₁) .fst) short) }) witnesses)
