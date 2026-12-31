{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFinalBridge where

-- On a fixed pair, compare arbitrary final lifts. Re-read the first
-- lift in the rows of the second, then match the two labels there.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)

import ProbeEarlyPair
import ProbeNinthComparison
import ProbeCommonBase
import ProbeCommonTrial
import PartialFifthOperation as Partial
open import Cubical.Data.Sum.Base using (inl)
import ProbeEarlyAlignment
import ProbeAgreement
import ProbeFinalInput
import ProbeFrontObservation
import ProbeFinalTransfer

import ProbeContext

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization)

  open ProbeEarlyPair.Over tower using (Pair; last; Reach; view; module At-test)
  open ProbeNinthComparison.Over tower using (Hit)
  open ProbeCommonBase.Over tower using (Common)
  open ProbeCommonTrial.Over.At.Side tower using (OK; module For)
  open ProbeAgreement.Over.For tower using (Agree)
  module With (reach : Reach) (a : Pair) where
    open At-test.At-row reach using (Final)
    open ProbeFrontObservation.Over.At tower reach using (Choice)
    module V (v : Realization) = Partial.Over false X₃ o₃ ready presented v using (module A)
    Full : Realization → Type
    Full v = V.A.Observation v
    module A (v : Realization) (u : Choice v) =
      ProbeFinalTransfer.Over.With.Fixed tower reach a v u using (datum; module Compare)
    module On (v : Realization) (c₀ : Choice v) (r : Final v a) where
      g = fst r
      d = fst (snd r)
      l = fst (snd (snd r))
      f = fst (snd (snd (snd r)))
      pin = snd (snd (snd (snd (snd r))))
      u : Common
      u = A.datum v c₀ g d
      abstract
        valid : OK u v
        valid = ProbeFinalInput.Over.With.valid tower u v v
          ((refl , refl , refl , refl) , T.∣ inl refl ∣₁) l f refl

    module Compare (hit : Hit) (v w : Realization) (agreement : Agree v w)
        (c₀ : Choice v) (r : Final v a) (s : Final w a) where
      private module L = On v c₀ r using (d; f; g; l; pin; u)
      private module R₀ = On w c₀ s using (d; g; pin; valid)
      middle : Common
      middle = A.datum w c₀ L.g L.d
      abstract
        valid : OK middle w
        valid = ProbeFinalInput.Over.With.valid tower middle v w agreement L.l L.f refl
        same : ∣ L.u ∣₂ ≡ ∣ middle ∣₂
        same = sym (ProbeFrontObservation.Over.Compare.common tower reach v w c₀
          L.g (fst L.d) (fst (snd L.d)) (snd (snd (snd (fst agreement)))))
      private
        abstract
          tags : T.∥ last L.g ≡ last R₀.g ∥₁
          tags = ProbeEarlyAlignment.Over.At-map.tags tower v w agreement L.g R₀.g L.pin R₀.pin
            (ProbeEarlyAlignment.Over.At.Given.e tower reach a L.g R₀.g L.d R₀.d)
      module At (x : Full w) where
        open A.Compare w c₀ hit L.g R₀.g L.d R₀.d valid R₀.valid tags x
          public using (Result; obtain)
