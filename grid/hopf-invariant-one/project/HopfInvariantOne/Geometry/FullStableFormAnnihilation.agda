{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FullStableFormAnnihilation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isOfHLevelPath)
open import Cubical.Data.Nat using (ℕ; suc; _+_; inj-m+; +-zero)
open import Cubical.Data.Nat.Order using (_<_; ¬-<-zero; zero-<suc)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.StableReducedOperationAction as A
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.StableOperationWordAction as W

module At (X : Pointed₀) (N : ℕ) (f : Full.Forms.G X N .fst) where
  private module B = AbGroupStr (ℤ/2 .snd)
  on-coordinate : (m : ℕ) (off : ¬ (m ≡ N)) (g : X →∙ EM∙ ℤ/2 m) (u : coHomRed N ℤ/2 (EM∙ ℤ/2 m)) →
    f .fst .fst (coHomFun∙ N g u) ≡ B.0g
  on-coordinate m off g = ST.elim (λ _ → isOfHLevelPath 2 B.is-set _ _)
    (λ z → funExt⁻ (f .snd) (m , off , z , ST.∣ g ∣₂))
  module Operation (k a : ℕ) (small : suc a < suc k) (b : Op.Operations (suc a) .fst) (p : suc k + suc a ≡ N) where
    private
      n = suc k
      e = suc a
      module O = A.At k e small b using (module On; natural)
      K = EM∙ ℤ/2 n
      u : coHomRed n ℤ/2 K
      u = ST.∣ idfun∙ K ∣₂
      off : ¬ (n ≡ N)
      off q = ¬-<-zero (subst (0 <_) (inj-m+ {m = n} (p ∙ sym q ∙ sym (+-zero n))) zero-<suc)
      out = subst (λ d → coHomRed d ℤ/2 X) p
      on : (g : X →∙ K) → f .fst .fst (out (O.On.action X .fst ST.∣ g ∣₂)) ≡ B.0g
      on g = cong (λ z → f .fst .fst (out z)) (cong (O.On.action X .fst) (cong ST.∣_∣₂ (sym (∘∙-idʳ g))) ∙ O.natural g u)
        ∙ cong (f .fst .fst) (sym (W.Pull.cast g p (O.On.action K .fst u)))
        ∙ on-coordinate n off g (subst (λ d → coHomRed d ℤ/2 K) p (O.On.action K .fst u))
    vanishes : (z : coHomRed n ℤ/2 X) → f .fst .fst (out (O.On.action X .fst z)) ≡ B.0g
    vanishes = ST.elim (λ _ → isOfHLevelPath 2 B.is-set _ _) on
