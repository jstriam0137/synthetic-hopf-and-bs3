{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TwentyRelativeMatch where

-- Specify when two lists of observations agree after a change of lift.
-- The last row allows a correction by the third square of the degree-60 class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_; coHomRed)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (Q)
open import SteenrodChains using (shift; count)
open import Cubical.Data.Nat using (_+_)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations; EMCoordinates)
open import TwentyRelativeDomain using (coordinates)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import TwentyFoldRead

private
  T : EMCoordinates
  EMCoordinates.count T = count Q
  EMCoordinates.degree T i = 42 + shift Q (fst i)

Either : {Y : Pointed₀} (a b c : coHomRed 63 ℤ/2 Y) → Type
Either {Y} a b c = (a ≡ b) ⊎ (a ≡ _+ₕ∙_ {n = 63} {G = ℤ/2} {A = Y} b c)

module Over (l : Bool) (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open TwentyFoldRead.On l X o using (module C; read)
  Y = C.next
  m = C.m ∘∙ (C.p ∘∙ C.projection)
  module Pair (r s : Observations Y T) (θ : Y →∙ Y) where
    record Matched (extra : Type) : Type where
      field
        projection : C.projection ∘∙ θ ≡ C.projection
        fold : ∣ read ∘∙ θ ∣₂ ≡ ∣ read ∣₂
        row0 : ∣ s (0 , tt) ∘∙ θ ∣₂ ≡ ∣ r (0 , tt) ∣₂
        row1 : ∣ s (1 , tt) ∘∙ θ ∣₂ ≡ ∣ r (1 , tt) ∣₂
        row2 : ∣ s (2 , tt) ∘∙ θ ∣₂ ≡ ∣ r (2 , tt) ∣₂
        row3 : ∣ s (3 , tt) ∘∙ θ ∣₂ ≡ ∣ r (3 , tt) ∣₂
        row4 : ∣ s (4 , tt) ∘∙ θ ∣₂ ≡ ∣ r (4 , tt) ∣₂
        row5 : extra

    Matches : Type
    Matches = Matched (Either {Y} ∣ s (5 , tt) ∘∙ θ ∣₂ ∣ r (5 , tt) ∣₂ (SqRed⁺ {A = Y} 60 3 ∣ m ∣₂))

    module Matches (z : Matches) where
      open Matched z public
