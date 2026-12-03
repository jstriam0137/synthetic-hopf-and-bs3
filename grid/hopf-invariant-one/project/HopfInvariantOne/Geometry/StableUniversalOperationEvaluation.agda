{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableUniversalOperationEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.RepresentedOperationCategory as Rep
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

module At (k d : ℕ) (inside : d < suc k) where
  private module S = Stable.At k d inside using (K; reduced; module S)
  K = S.K
  universal : coHomRed (suc k) ℤ/2 K
  universal = ST.∣ idfun∙ K ∣₂
  evaluate : Op.Operations d .fst → coHomRed (suc k + d) ℤ/2 K
  evaluate a = Act.At.On.action k d inside a K .fst universal
  abstract
    chart : (a : Op.Operations d .fst) → evaluate a ≡ S.reduced .fst .fst a
    chart a = cong (Act.Positive.reduce (k + d) K .fst .fst)
      (Rep.right {n = suc k} {m = suc k + d} (S.S.equivalence .fst .fst a))
    faithful : (a b : Op.Operations d .fst) → evaluate a ≡ evaluate b → a ≡ b
    faithful a b p = sym (retEq (S.reduced .fst) a)
      ∙ cong (invEq (S.reduced .fst)) (sym (chart a) ∙ p ∙ chart b) ∙ retEq (S.reduced .fst) b
