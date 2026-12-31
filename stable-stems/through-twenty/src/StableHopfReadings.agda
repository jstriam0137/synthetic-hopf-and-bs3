{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StableHopfReadings where

-- Read products by the Hopf maps along the σ², η²d₀, ηη* and
-- νd₀ paths. All row tests are checked by reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import AdamsDoubleReadout as Read
open import StableProfiles
open import StableTower
import StableTimeline
import HopfRow

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₆; t₅; t₃; t₂; t₁; X₀; o₀; X₁; o₁; module R₁′; X₂; o₂; module R₂′; o₃; module R₃′; X₄; o₄;
     X₅; o₅; module R₅′; o₆; module R₆′)

  module FirstSigma (f : S₊∙ 53 →∙ S₊∙ 46) where
    module A = Read.At 44 using (Hit; Reads)
    module B = Read.At 51 using (Hit; Reads)
    reads = HopfRow.Step.AtMap.Given.reads P0 44 X₀ o₀ (0 , tt) 8 8 (R1 3)
      f ST.∣ o₁ (3 , tt) ∣₂ (6 , refl) refl tt refl
      (R₁′.incidence (snd t₁) (3 , tt))
    lifts = HopfRow.Step.AtMap.Given.lifts P0 44 X₀ o₀ (0 , tt) 8 8 (R1 3)
      f ST.∣ o₁ (3 , tt) ∣₂ (6 , refl) refl tt refl
      (R₁′.incidence (snd t₁) (3 , tt))

  module SecondSigma (f : S₊∙ 60 →∙ S₊∙ 53) where
    module A = Read.At 51 using (Hit; Reads)
    module B = Read.At 58 using (Hit; Reads)
    reads = HopfRow.Step.AtMap.Given.reads P1 43 X₁ o₁ (3 , tt) 16 8 (R2 6)
      f ST.∣ o₂ (6 , tt) ∣₂ (6 , refl) refl tt refl
      (R₂′.incidence (snd t₂) (6 , tt))
    lifts = HopfRow.Step.AtMap.Given.lifts P1 43 X₁ o₁ (3 , tt) 16 8 (R2 6)
      f ST.∣ o₂ (6 , tt) ∣₂ (6 , refl) refl tt refl
      (R₂′.incidence (snd t₂) (6 , tt))

  module FirstEta (f : S₊∙ 61 →∙ S₊∙ 60) where
    module A = Read.At 58 using (Hit; Reads)
    module B = Read.At 59 using (Hit; Reads)
    reads = HopfRow.Step.AtMap.Given.reads P4 40 X₄ o₄ (3 , tt) 20 2 (R5 5)
      f ST.∣ o₅ (5 , tt) ∣₂ (0 , refl) refl tt refl
      (R₅′.incidence (snd t₅) (5 , tt))
    lifts = HopfRow.Step.AtMap.Given.lifts P4 40 X₄ o₄ (3 , tt) 20 2 (R5 5)
      f ST.∣ o₅ (5 , tt) ∣₂ (0 , refl) refl tt refl
      (R₅′.incidence (snd t₅) (5 , tt))

  module SecondEta (f : S₊∙ 62 →∙ S₊∙ 61) where
    module A = Read.At 59 using (Hit; Reads)
    module B = Read.At 60 using (Hit; Reads)
    reads = HopfRow.Step.AtMap.Given.reads P5 39 X₅ o₅ (5 , tt) 22 2 (R6 5)
      f ST.∣ o₆ (5 , tt) ∣₂ (0 , refl) refl tt refl
      (R₆′.incidence (snd t₆) (5 , tt))
    lifts = HopfRow.Step.AtMap.Given.lifts P5 39 X₅ o₅ (5 , tt) 22 2 (R6 5)
      f ST.∣ o₆ (5 , tt) ∣₂ (0 , refl) refl tt refl
      (R₆′.incidence (snd t₆) (5 , tt))

  module StarEta (f : S₊∙ 63 →∙ S₊∙ 62) where
    module A = Read.At 60 using (Hit; Reads)
    module B = Read.At 61 using (Hit; Reads)
    reads = HopfRow.Step.AtMap.Given.reads P2 42 X₂ o₂ (8 , tt) 20 2 (R3 7)
      f ST.∣ o₃ (7 , tt) ∣₂ (0 , refl) refl tt refl
      (R₃′.incidence (snd t₃) (7 , tt))
    lifts = HopfRow.Step.AtMap.Given.lifts P2 42 X₂ o₂ (8 , tt) 20 2 (R3 7)
      f ST.∣ o₃ (7 , tt) ∣₂ (0 , refl) refl tt refl
      (R₃′.incidence (snd t₃) (7 , tt))

  module KappaNu (f : S₊∙ 63 →∙ S₊∙ 60) where
    module A = Read.At 58 using (Hit; Reads)
    module B = Read.At 61 using (Hit; Reads)
    reads = HopfRow.Step.AtMap.Given.reads P4 40 X₄ o₄ (3 , tt) 22 4 (R5 6)
      f ST.∣ o₅ (6 , tt) ∣₂ (2 , refl) refl tt refl
      (R₅′.incidence (snd t₅) (6 , tt))
    lifts = HopfRow.Step.AtMap.Given.lifts P4 40 X₄ o₄ (3 , tt) 22 4 (R5 6)
      f ST.∣ o₅ (6 , tt) ∣₂ (2 , refl) refl tt refl
      (R₅′.incidence (snd t₅) (6 , tt))
