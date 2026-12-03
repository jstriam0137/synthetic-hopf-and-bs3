{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinCommonConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.ColoredJoinFacetInput using (entry)
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (disk-arrow)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module At (U : Type₀) (s d : ℕ) (G : AbGroup ℓ-zero)
  (h : U → typ (Loops s (EM∙ G d))) (i : F.Fin (suc (suc s))) where
  module L = LES.Sequence (disk-arrow U s) G d using (connecting)
  abstract
    value : coHomRed (suc d) G (cofib∙ (disk-arrow U s .fst))
    value = L.connecting .fst ST.∣ entry U s (EM∙ G d) h i ∣₂
    computes : value ≡ L.connecting .fst ST.∣ entry U s (EM∙ G d) h i ∣₂
    computes = refl
