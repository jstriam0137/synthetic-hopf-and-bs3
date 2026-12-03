{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinNegativeDegrees where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as R
import HopfInvariantOne.Geometry.ColoredJoinTotalLayers as L
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as P

level : (s h : ℕ) (Z : Pointed₀) → isOfHLevel (s + h) (typ Z) → isOfHLevel h (typ (Loops s Z))
level zero h Z l = l
level (suc s) h Z l = level s h (Ω Z) (isOfHLevelPath' (s + h) l (pt Z) (pt Z))

module At (B : Type₀) (b₀ : B) (m s d : ℕ) (G : AbGroup ℓ-zero) (lt : d < s) where
  module X = L.At B b₀ m s using (Layer; Parameters; normalized; module Rows)
  module Raw = X.Rows.Row using (split; module W)
  Z = EM∙ G d
  private
    loops-prop : isProp (typ (Loops s Z))
    loops-prop = level s 1 Z (subst (λ j → isOfHLevel j (typ Z))
      (+-suc (lt .fst) (suc d) ∙ cong suc (lt .snd) ∙ sym (+-suc s 0 ∙ cong suc (+-zero s)))
      (isOfHLevelPlus (lt .fst) (hLevelEM G d)))
    summands = λ (t : P.Label m s) → R.At.Parameter.equivalence s Z (X.Parameters t)
    wedge-prop : isProp (Raw.W.W →∙ Z)
    wedge-prop = isOfHLevelRespectEquiv 1 (isoToEquiv (Raw.W.Maps.mapping Z)) (isPropΠ λ t →
      isOfHLevelRespectEquiv 1 (summands t) (isPropΠ λ _ → loops-prop))
    maps-prop : isProp (X.Layer →∙ Z)
    maps-prop = isOfHLevelRespectEquiv 1 (isoToEquiv (post∘∙equiv
      (compEquiv∙ (invEquiv∙ Raw.split) X.normalized))) wedge-prop

  zero-class : (x : coHomRed d G X.Layer) → x ≡ 0ₕ∙ d
  zero-class = ST.elim (λ _ → ST.isSetPathImplicit) (λ h → cong ST.∣_∣₂ (maps-prop h (const∙ _ _)))
