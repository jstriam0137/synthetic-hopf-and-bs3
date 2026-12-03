{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.CohomologyDisjointPointNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (adjoin-map)
open import HopfInvariantOne.Geometry.ColoredJoinSphereShift using (ordinary)

module At (G : AbGroup ℓ-zero) (d : ℕ) {X Y : Type₀} (f : X → Y) where
  private
    eX = ordinary X G d .fst
    eY = ordinary Y G d .fst
    c = coHomFun {G = G} d f
    r = coHomFun∙ {G = G} d (adjoin-map f)
  agrees : ∀ v → c (eY .fst v) ≡ eX .fst (r v)
  agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ h → refl

  detects : isEquiv c → isEquiv r
  detects e = subst isEquiv (funExt λ v → cong (invEq eX) (agrees v) ∙ retEq eX (r v))
    (compEquiv (compEquiv eY (c , e)) (invEquiv eX) .snd)
