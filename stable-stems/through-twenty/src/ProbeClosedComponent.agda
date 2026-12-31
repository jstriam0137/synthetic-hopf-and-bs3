{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeClosedComponent where

-- Supply the low lifts, the sphere comparison and the agreement
-- of second rows from the original sphere tower.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)
open import ChosenProbe using (c; reads)
import TwentyRelativeStart
import TwentyRelativeCommon
import ProbeFirstFourPull
import ProbeLowerStart
import ProbeLowerMeasurements
import ProbeLowerRaw
import ProbeJointComponent
import ProbeRowAgreement
import ProbeSeventhSphere
import FourteenMooreAxes

module Over (t : T₁₂) where
  open TwentyRelativeStart.Over t using (Start; Realization; exists)
  open ProbeFirstFourPull.Over.Given t c reads using (Proof; module At)
  open ProbeLowerMeasurements.Over t using (Input)
  open ProbeLowerRaw.Over t using (Raw)
  start : Realization → Type
  start v = T.∥ Start v ∥₁
  private module A = ProbeJointComponent.Over.For t start using (module Mark; module Given)
  abstract
    reach : ProbeSeventhSphere.Over.Reach t
    reach = FourteenMooreAxes.Over.D.reach t
  private
    abstract
      init : T.∥ Σ[ v ∈ Realization ] start v ∥₁
      init = T.map (λ { (v , s) → v , T.∣ s ∣₁ }) exists
      first-four : (v : Realization) → Start v → T.∥ Proof v ∥₁
      first-four v (b , u , a , p , f , normal) =
        At.obtain v a (TwentyRelativeCommon.Over.At.base t b u a p f) normal
      begin : (v : Realization) → start v → T.∥ Σ[ a ∈ Input ] Raw v a ∥₁
      begin v p = ProbeLowerStart.Over.obtain t v (T.rec T.squash₁ (first-four v) p)
      second : (v w : Realization) → start v → start w →
        ∣ fst (w (2 , tt)) ∣₂ ≡ ∣ fst (v (2 , tt)) ∣₂
      second v w p q = sym (fst (snd (snd (fst (ProbeRowAgreement.Over.For.Given.agree t v w p q)))))
  abstract
    chosen : A.Mark.Marked
    chosen = A.Given.marked reach init begin second
