{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeEarlyPair where

-- The surviving data sit in one component of an ordinary type.
-- The point is specified over U⁺, its comparison only over W′.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower using (T₁₂)
open import ProbeWideMark using (W; to-U)

open import ProbeRotationColumns using (M)
open import ProbeProjectiveRestriction using (W′; restrict)
open import ProbeTopMismatch using (connected) renaming (A to Tail)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import ProbeRotationCalibration as Cal
import ProbeResidualSpace
import ProbeFrontCapture
import ProbeFrontPath
import ProbeFrontControl
import ProbeSeventhSphere
import ProbeEarlyData
import ProbeStrictNormal
import ProbeFifthBase

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; Realization; Y)

  open ProbeEarlyData.Over X₃ o₃ using (Early)
  open ProbeFifthBase.Over tower public using (first; last; aligned; Low; Pin; tag; module For)
  open ProbeStrictNormal.Over tower public using (View; view)
  open ProbeFrontPath.Over tower using (β; tail)
  open ProbeFrontControl.Over tower using (target; module At)
  open ProbeSeventhSphere.Over tower public using (Reach)
  private
    module Res = ProbeResidualSpace.Over.From X₃ o₃ Tail connected β using (μ)
    open ProbeFrontCapture.Over X₃ o₃ using (move; delta)
  Lower = typ U⁺ → Early
  Across : Lower → Type
  Across a = (w : typ W) → fst (a (fst to-U w)) ≡ target w
  Small : Lower → Type
  Small a = (y : typ W′) → let w = fst restrict y in fst (a (fst to-U w)) ≡ target w
  Pair = Σ[ a ∈ Lower ] Small a
  sample : (a : Lower) → Across a → Pair
  sample a p = a , λ y → p (fst restrict y)

  turn : (a : Lower) → Across a → typ W → typ M
  turn a p w = delta {x = fst (a (fst to-U w))} (move (p w) (Res.μ (fst tail w)))
    (snd (a (fst to-U w)))
  Ready : (a : Lower) → Across a → Type
  Ready a p = Σ[ e ∈ turn a p (pt W) ≡ pt M ] Cal.Tame (turn a p , e)

  Lifts : Realization → Pair → Type
  Lifts v a = Σ[ g ∈ (U⁺ →∙ Y) ] Σ[ p ∈ Across (first g) ]
    Ready (first g) p × Low g v × Pin g × (sample (first g) p ≡ a)

  module Side (v : Realization) where
    Bit : (U⁺ →∙ Y) → Type
    Bit g = fst Reading.character (coHomFun∙ 63 g (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂)) ≡ false
    Fifth : (U⁺ →∙ Y) → Type
    Fifth g = ∣ fst (v (5 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 63
    Pinned : (U⁺ →∙ Y) → Type
    Pinned h = T.∥ Σ[ g ∈ (U⁺ →∙ Y) ] Σ[ e ∈ Low g v ] Pin g × (first h ≡ first g) ×
      (last h ≡ tag (For.change g v e)) ∥₁

  module At-test (reach : Reach) where
    module N = At reach using (module A)
    strip : (typ U⁺ → View) → Lower
    strip a x = fst (a x)
    module At-view (a : typ U⁺ → View) (p : Across (strip a)) where
      module L = N.A.At-map (λ x → fst (fst (a x))) p using (path; Marked; normalize; Track)
      Here = Σ[ h ∈ L.Marked ] ((x : typ U⁺) → snd (a x) ≡ L.path h x)

    Details : Pair → (typ U⁺ → View) → Type
    Details a f = Σ[ p ∈ Across (strip f) ]
      Ready (strip f) p × At-view.Here f p × (sample (strip f) p ≡ a)
    module At-row (v : Realization) where
      open Side v
      Final : Pair → Type
      Final a = Σ[ h ∈ (U⁺ →∙ Y) ] Details a (view h) × Low h v × Fifth h × Bit h × Pinned h
