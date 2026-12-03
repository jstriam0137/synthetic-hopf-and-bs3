{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17DetectedAttachmentPair where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

private module H = AbGroupStr (πAb 72 (S₊∙ 60) .snd)

Arrow₁ = S₊∙ 67 →∙ S₊∙ 60
Arrow₂ = S₊∙ 74 →∙ S₊∙ 67
Low : Arrow₁ → 8 ≤ 60 → Type₀
Low f p = Witness (cofib∙ (f .fst)) 60 8 p
High : Arrow₂ → 8 ≤ 67 → Type₀
High g q = Witness (cofib∙ (g .fst)) 67 8 q
Zero : Arrow₁ → Arrow₂ → Type₀
Zero f g = H._+_ (Rep.At.cl 72 (f ∘∙ g)) (Rep.At.cl 72 (f ∘∙ g)) ≡ H.0g

Pair : Type₀
Pair = Σ[ f ∈ Arrow₁ ] Σ[ g ∈ Arrow₂ ] Σ[ p ∈ (8 ≤ 60) ] Σ[ q ∈ (8 ≤ 67) ] (Low f p × (High g q × Zero f g))
module Fields (v : Pair) where
  first = v .fst
  second = v .snd .fst
  low-bound = v .snd .snd .fst
  high-bound = v .snd .snd .snd .fst
  first-detects = v .snd .snd .snd .snd .fst
  second-detects = v .snd .snd .snd .snd .snd .fst
  double-zero = v .snd .snd .snd .snd .snd .snd
