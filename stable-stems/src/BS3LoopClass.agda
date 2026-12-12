{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BS3LoopClass where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
import Cubical.HITs.SetTruncation as ST
open import BS3OctonionicProjection using (projection)
open import StemSeven.Stable using (K; stabilize)
open import BS3MeridianAgreement public using (loop-projection; pointed-class; pointed-comparison)
open import BS3MeridianAgreement using (compare)

abstract
  suspended : ST.∣ suspMap 14 projection ∣₂ ≡ ST.∣ suspMap 14 loop-projection ∣₂
  suspended = compare ST.squash₂ (λ h → ST.∣ suspMap 14 h ∣₂)

  stable : stabilize projection ≡ stabilize loop-projection
  stable = compare (GroupStr.is-set (snd K)) stabilize
