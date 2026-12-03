{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedGeometricCoefficientEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Geometry.StableOperationWordAction as Word
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.StableReducedOperationUnit as Unit
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientAction as B

module At (Z : Pointed₀) (k w : ℕ) (room : w ≤ k) where
  Actual : ℕ → AbGroup ℓ-zero
  Actual n = coHomRedGr (suc n) ℤ/2 Z
  module G = B.At Z k w room using (H; module In; small)
  module In (g e : ℕ) (lo : g + e ≤ w) (z : G.H g .fst) where
    eval : AbGroupHom (Op.Operations e) (G.H (g + e))
    eval = compGroupHom (Word.At.On.evaluation (k + g) e (G.small g e lo) Z z) (Grade.At.hom Actual (sym (+-assoc k g e)))
    computes : (c : Op.Operations e .fst) → eval .fst c ≡ G.In.act g e lo c .fst z
    computes c = refl
  abstract
    unit : (g : ℕ) (lo : g + 0 ≤ w) (z : G.H g .fst) →
      subst (λ t → G.H t .fst) (+-zero g) (G.In.act g 0 lo Unit.unit .fst z) ≡ z
    unit g lo z = sym (substComposite (λ i → Actual i .fst) p q v)
      ∙ cong (λ r → subst (λ j → Actual j .fst) r v) (isSetℕ _ _ (p ∙ q) (+-zero (k + g)))
      ∙ cong (λ r → subst (λ j → coHomRed j ℤ/2 Z) r v)
        (isSetℕ _ _ (cong suc (+-zero (k + g))) (+-zero (suc (k + g))))
      ∙ Unit.At.acts (k + g) (G.small g 0 lo) Z z
      where
      p : (k + g) + 0 ≡ k + (g + 0)
      p = sym (+-assoc k g 0)
      q : k + (g + 0) ≡ k + g
      q = cong (k +_) (+-zero g)
      v : Actual ((k + g) + 0) .fst
      v = Act.At.On.action (k + g) 0 (G.small g 0 lo) Unit.unit Z .fst z
