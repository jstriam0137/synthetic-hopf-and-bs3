{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerSquare where

-- The second lifted equation detects Sq² of the third difference.
-- The fourth, fifth and higher coordinates are allowed to vary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower using (T₁₂)
open import ChosenProbe using (c)

open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbeEquations using () renaming (module C to G₀)
import RelativeThirdCoordinate
import ProbeFifthBase
import ProbeLowerMeasurements
import ProbeLowerComponent
open import ProbeRotationColumns using (M; entry)
import ProbeLowerRaw
import ProbeShiftEarly
open import ProbeComparisonProduct using (_∧c_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺-natural)
open import ProbeMatchRule using (Move)
import ProbeCupDifference
import EMTrackClass
import ProbeLowerRotation
import ProbeUpperVariation
abstract
  point : {X : Pointed₀} (u : typ X → typ M) → T.∥ u (pt X) ≡ pt M ∥₁
  point {X} u = inhabited (isConnectedPath 1 e (u (pt X)) (pt M))
    where
    e : isConnected 2 (typ M)
    e = isConnectedSubtr 2 51 (isConnectedEM 52) ∧c
      (isConnectedSubtr 2 52 (isConnectedEM 53) ∧c isConnectedSubtr 2 53 (isConnectedEM 54))

open import ProbeContext using (U⁺)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
  open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
  open ProbeLowerComponent.Over tower using (base)
  open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

  open ProbeLowerRaw.Over tower using (Raw)
  open ProbeLowerMeasurements.Over tower using (module Between; change; moved; a₃)
  module E = ProbeShiftEarly.Over X₃ o₃ using (shift; change; choose; along)
  private module R₀ = ProbeLowerRotation.Over tower using (shift; module At-map; cu)
  module D = EMTrackClass.At ℤ/2 52 using (module On)
  private module V = ProbeUpperVariation.Over X₃ o₃ ready presented using (module Over-map)

  module For (a b : Input) (u : Move) where
    open Between u a b using (δ₃)
    t : typ U⁺ → typ M
    t x = fst (E.choose (fst k x) (a x) (moved u b x))

    module At-point (e : t (pt U⁺) ≡ pt M) where
      r : U⁺ →∙ M
      r = t , e
      abstract
        part : δ₃ ≡ ∣ entry 3 ∘∙ r ∣₂
        part = cong (D.On.difference U⁺ (a₃ a))
          (funExt λ x → sym (cong (λ m → fst (snd m))
            (snd (E.choose (fst k x) (a x) (moved u b x)))))
          ∙ ProbeCupDifference.At-degree.On.adjust 52 U⁺ (a₃ a) (entry 3 ∘∙ r)
        align : base (R₀.shift a r) ≡ base b
        align = funExt λ x → E.along (fst k x) (a x) (b x) (change u x)

      module Compare (v w : Realization) (g g′ : U⁺ →∙ Y)
        (l : Low g v) (p : Pin g) (f : first g ≡ base a)
        (l′ : Low g′ w) (p′ : Pin g′) (f′ : first g′ ≡ base b) where
        private module N = R₀.At-map g r using (h; module For; preserves)
        private
          start : first N.h ≡ first g′
          start = N.preserves a f ∙ align ∙ sym f′
          module Z = V.Over-map.Along v R₀.cu N.h g′ (aligned N.h g′ start (p ∙ sym p′)) using (same)

        abstract
          square : ∣ fst (w (2 , tt)) ∣₂ ≡ ∣ fst (v (2 , tt)) ∣₂ → SqRed⁺ 53 2 δ₃ ≡ 0ₕ∙ 55
          square h = cong (SqRed⁺ 53 2) part ∙ sym (SqRed⁺-natural 53 2 r ∣ entry 3 ∣₂)
            ∙ N.For.second v (fst (snd (snd (snd l)))) (sym (fst (snd (snd Z.same)))
              ∙ cong (coHomFun∙ 55 g′) (sym h) ∙ fst (snd (snd (snd l′))))

    abstract
      closed : (v w : Realization) → Raw v a → Raw w b →
        ∣ fst (w (2 , tt)) ∣₂ ≡ ∣ fst (v (2 , tt)) ∣₂ → SqRed⁺ 53 2 δ₃ ≡ 0ₕ∙ 55
      closed v w (g , l , p , f) (g′ , l′ , p′ , f′) h =
        T.rec (squash₂ (SqRed⁺ 53 2 δ₃) (0ₕ∙ 55))
          (λ e → At-point.Compare.square e v w g g′ l p f l′ p′ f′ h) (point {X = U⁺} t)
