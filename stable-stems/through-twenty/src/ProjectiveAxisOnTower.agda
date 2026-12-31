{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProjectiveAxisOnTower where

-- This family is defined before any of the higher rows are killed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import SuspendedProjectiveClass using (K)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower using (T₁₂)
import ProjectiveAxisReadings
import ProjectiveAxisSupport
import LoopFamilyReadout
import FreeSteenrodLayer
open import StableProfiles using (P2)
import StableTimeline

module Over (t : T₁₂) (U : Pointed₀) (x v : U →∙ K 51) (w : U →∙ K 61) where
  open StableTimeline.Over t using (module B₂; t₃; module R₃′; o₃)
  private module L = FreeSteenrodLayer.Layer P2 43
  module A = ProjectiveAxisSupport.On U x v w
  private module F = LoopFamilyReadout.At U A.entry using (module On)
  module W = F.On B₂.S.q L.fundamental L.reads using (j; reads)
  open W public using (j)

  module Given (first : SqRed⁺ 51 1 ∣ x ∣₂ ≡ 0ₕ∙ 52) where
    open ProjectiveAxisReadings.On U x v w first using (expected; row; h; m; seventh; eighth)

    abstract
      read₀ : coHomFun∙ 46 j ∣ o₃ (0 , tt) ∣₂ ≡ 0ₕ∙ 46
      read₀ = W.reads (0 , tt) ∣ o₃ (0 , tt) ∣₂ (R₃′.incidence (snd t₃) (0 , tt)) ∙ row (0 , tt)

      read₁ : coHomFun∙ 49 j ∣ o₃ (1 , tt) ∣₂ ≡ 0ₕ∙ 49
      read₁ = W.reads (1 , tt) ∣ o₃ (1 , tt) ∣₂ (R₃′.incidence (snd t₃) (1 , tt)) ∙ row (1 , tt)

      read₂ : coHomFun∙ 53 j ∣ o₃ (2 , tt) ∣₂ ≡ 0ₕ∙ 53
      read₂ = W.reads (2 , tt) ∣ o₃ (2 , tt) ∣₂ (R₃′.incidence (snd t₃) (2 , tt)) ∙ row (2 , tt)

      read₃ : coHomFun∙ 54 j ∣ o₃ (3 , tt) ∣₂ ≡ 0ₕ∙ 54
      read₃ = W.reads (3 , tt) ∣ o₃ (3 , tt) ∣₂ (R₃′.incidence (snd t₃) (3 , tt)) ∙ row (3 , tt)

      read₄ : coHomFun∙ 55 j ∣ o₃ (4 , tt) ∣₂ ≡ h
      read₄ = W.reads (4 , tt) ∣ o₃ (4 , tt) ∣₂ (R₃′.incidence (snd t₃) (4 , tt)) ∙ row (4 , tt)

      read₅ : coHomFun∙ 60 j ∣ o₃ (5 , tt) ∣₂ ≡ m
      read₅ = W.reads (5 , tt) ∣ o₃ (5 , tt) ∣₂ (R₃′.incidence (snd t₃) (5 , tt)) ∙ row (5 , tt)

      read₆ : coHomFun∙ 61 j ∣ o₃ (6 , tt) ∣₂ ≡ 0ₕ∙ 61
      read₆ = W.reads (6 , tt) ∣ o₃ (6 , tt) ∣₂ (R₃′.incidence (snd t₃) (6 , tt)) ∙ row (6 , tt)

      read₇ : coHomFun∙ 63 j ∣ o₃ (7 , tt) ∣₂ ≡ seventh
      read₇ = W.reads (7 , tt) ∣ o₃ (7 , tt) ∣₂ (R₃′.incidence (snd t₃) (7 , tt)) ∙ row (7 , tt)

      read₈ : coHomFun∙ 64 j ∣ o₃ (8 , tt) ∣₂ ≡ eighth
      read₈ = W.reads (8 , tt) ∣ o₃ (8 , tt) ∣₂ (R₃′.incidence (snd t₃) (8 , tt)) ∙ row (8 , tt)
