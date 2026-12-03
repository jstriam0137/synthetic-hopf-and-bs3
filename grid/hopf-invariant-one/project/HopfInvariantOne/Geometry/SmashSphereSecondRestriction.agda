{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashSphereSecondRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→; ⋀comm→∙; ⋀comm→²)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereInitialEMStage as First
import HopfInvariantOne.Geometry.SmashSphereFirstRestriction as Left

module At (n q d : ℕ) where
  private
    module I = First.Initial n
    X = S₊∙ (suc n)
    Y = S₊∙ q
    Z = EM∙ ℤ/2 (q + d)
    incl = idfun∙ Y ⋀→∙ I.S.projection

  abstract
    right-restriction : (u : Y ⋀∙ X →∙ Z)
      → PT.∥ u ∘∙ incl ≡ const∙ (Y ⋀∙ I.S.next) Z ∥₁
    right-restriction u = PT.map (λ null → →∙Homogeneous≡ (isHomogeneousEM (q + d))
      (funExt λ x → cong (u .fst) (sym (⋀comm→² (incl .fst x)))
        ∙ cong (λ a → u .fst (⋀comm→ a)) (λ i → ⋀comm-sq (idfun∙ Y) I.S.projection i .fst x)
        ∙ (λ i → null i .fst (⋀comm→ x))))
      (Left.At.smash-restriction n q d (u ∘∙ ⋀comm→∙))
