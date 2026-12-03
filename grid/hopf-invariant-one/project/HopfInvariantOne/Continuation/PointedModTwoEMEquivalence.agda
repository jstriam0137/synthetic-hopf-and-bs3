{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.PointedModTwoEMEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import HopfInvariantOne.Geometry.EMModTwoEndomorphisms as End

module At (p : ℕ) where
  private K = EM∙ ℤ/2 p

  identity : (e : K ≃∙ K) → ≃∙map e ≡ idfun∙ K
  identity e with End.classify p (≃∙map e)
  ... | true , eq = sym eq
  ... | false , eq = Empty.rec (End.distinct p
    (→∙Homogeneous≡ (isHomogeneousEM p) (funExt λ _ → sym (back .snd))
      ∙ cong (back ∘∙_) eq ∙ ≃∙→ret/sec∙ e .fst))
    where back = ≃∙map (invEquiv∙ e)

  unique : {Z : Pointed₀} (f g : K ≃∙ Z) → ≃∙map f ≡ ≃∙map g
  unique f g = isoFunInjective (pre∘∙equiv {A = K} (invEquiv∙ g)) (≃∙map f) (≃∙map g)
    (identity (compEquiv∙ f (invEquiv∙ g)) ∙ sym (≃∙→ret/sec∙ g .fst))
