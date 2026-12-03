{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalPullbackBarRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomHom∙; coHomFun∙)
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Continuation.SphericalSquareCartan as Sq
import HopfInvariantOne.Continuation.SphericalSlantOperations as Op
import HopfInvariantOne.Continuation.SphericalSlantHom as Slant
import HopfInvariantOne.Continuation.DesuspendedBarWordExtension as Shift

module At (X Y Z : Pointed₀) (into : X ⋀∙ Y →∙ Z) (m : ℕ) (v : S₊∙ (suc m) →∙ Y) where
  private
    q = suc m
    K : Pointed₀ → ℕ → Type₀
    K T n = coHomRed n ℤ/2 T
    slant : (d : ℕ) → AbGroupHom (coHomRedGr (suc (d + q)) ℤ/2 Z) (coHomRedGr (suc d) ℤ/2 X)
    slant d = compGroupHom (coHomHom∙ (suc (d + q)) into) (Slant.At.along X (suc d) q v)
    module S = Shift.At Z X q slant
    compatible : S.Compatible
    compatible d e small big θ x =
      cong down (sym (substCommSlice (K Z) (K (X ⋀∙ Y)) (λ n → coHomFun∙ n into) alignment raw)
        ∙ cong (subst (K (X ⋀∙ Y)) alignment) (sym (Act.At.natural (d + q) e big θ into x))
        ∙ cong (λ j → subst (K (X ⋀∙ Y)) j combined) (isSetℕ _ _ alignment (sym (Sq.At.degree X (suc d) m e))))
      ∙ Op.At.natural X Y d m e v small big θ (coHomFun∙ (suc (d + q)) into x)
      where
      down = Slant.At.along X (suc (d + e)) q v .fst
      raw = Act.At.On.action (d + q) e big θ Z .fst x
      combined = Act.At.On.action (d + q) e big θ (X ⋀∙ Y) .fst (coHomFun∙ (suc (d + q)) into x)
      alignment = cong suc (S.commute-degree d e)
  module From = S.From compatible
