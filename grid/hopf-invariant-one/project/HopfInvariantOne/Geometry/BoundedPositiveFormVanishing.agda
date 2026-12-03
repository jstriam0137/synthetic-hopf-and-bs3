{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedPositiveFormVanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.FullStableFormAnnihilation as Kill
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientAction as G
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act

module At (X : Pointed₀) (k w : ℕ) (ample : w ≤ k) where
  private module T = G.At X k w ample using (H; module In; small)
  module In (g a t : ℕ) (b : g + suc a ≤ w) (p : g + suc a ≡ t) (op : Op.Operations (suc a) .fst)
    (α : Full.Forms.G X (suc (k + t)) .fst) where
    private
      H : ℕ → Type₀
      H d = coHomRed d ℤ/2 X
      u = cong suc (sym (+-assoc k g (suc a)))
      v = cong (λ g → suc (k + g)) p
      module A = Act.At.On (k + g) (suc a) (T.small g (suc a) b) op X using (action)
    abstract
      vanishes : (x : T.H g .fst) → α .fst .fst (subst (λ n → T.H n .fst) p (T.In.act g (suc a) b op .fst x))
        ≡ AbGroupStr.0g (ℤ/2 .snd)
      vanishes x = cong (α .fst .fst) (sym (substComposite H u v (A.action .fst x)))
        ∙ Kill.At.Operation.vanishes X (suc (k + t)) α (k + g) a (T.small g (suc a) b) op (u ∙ v) x
