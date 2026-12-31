{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeAgreement where

-- What is needed from the three-cell comparison. The fourth row
-- already varies in a line for arbitrary realizations.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import StableTower using (T₁₂; x₃)
open import AdamsTerms using (H)
import StableTimeline
import TwentyRelativeStage as Stage
import TwentyRelativeDomain
import TwentyRelativeCoordinates

module Over (tower : T₁₂) where
  open StableTimeline.Over tower using (t₃; X₃; o₃)
  ready = fst (snd (snd (x₃ t₃)))
  presented = snd (snd (snd (x₃ t₃)))
  open Stage.At false X₃ o₃ ready presented using (Realization)
  Y = TwentyRelativeDomain.On.next false X₃ o₃
  open TwentyRelativeCoordinates.Over false X₃ o₃ ready presented using (m)
  private module J = AbGroupStr (snd (H Y 63))
  module For (r s : Realization) where
    b = ∣ fst (r (5 , tt)) ∣₂
    c = ∣ fst (s (5 , tt)) ∣₂
    last = SqRed⁺ 60 3 ∣ m ∣₂
    Fifth = T.∥ (c ≡ b) ⊎ (c ≡ b J.+ last) ∥₁
    Low = (∣ fst (r (0 , tt)) ∣₂ ≡ ∣ fst (s (0 , tt)) ∣₂) ×
          (∣ fst (r (1 , tt)) ∣₂ ≡ ∣ fst (s (1 , tt)) ∣₂) ×
          (∣ fst (r (2 , tt)) ∣₂ ≡ ∣ fst (s (2 , tt)) ∣₂) ×
          (∣ fst (s (3 , tt)) ∣₂ ≡ ∣ fst (r (3 , tt)) ∣₂)
    Agree = Low × Fifth
    module With (a : Agree) where
      same₀ : ∣ fst (r (0 , tt)) ∣₂ ≡ ∣ fst (s (0 , tt)) ∣₂
      same₀ = fst (fst a)
      same₁ : ∣ fst (r (1 , tt)) ∣₂ ≡ ∣ fst (s (1 , tt)) ∣₂
      same₁ = fst (snd (fst a))
      same₂ : ∣ fst (r (2 , tt)) ∣₂ ≡ ∣ fst (s (2 , tt)) ∣₂
      same₂ = fst (snd (snd (fst a)))
      same : ∣ fst (s (3 , tt)) ∣₂ ≡ ∣ fst (r (3 , tt)) ∣₂
      same = snd (snd (snd (fst a)))
      fifth : Fifth
      fifth = snd a
