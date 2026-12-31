{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RelativeThirdCoordinate where

-- The corrected fifth coordinate identifies the integral component
-- of every lift with Sq² Sq¹ of the degree-60 class, after reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ; lUnitₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import StableProfiles using (P3)
open import AdamsStage using (Spots)
open import TwentyRelativeDomain using (module On; module I)
private
  abstract
    cancel : (n : ℕ) (u v : EM ℤ/2 n) → u +ₖ v ≡ 0ₖ n → u ≡ v
    cancel n u v t = sym (rUnitₖ n u) ∙ cong (u +ₖ_) (sym (+ₖ≡id-ℤ/2 n v))
      ∙ assocₖ n u v v ∙ cong (_+ₖ v) t ∙ lUnitₖ n v

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X) where
  module C = On l X o
  m = C.m ∘∙ (C.p ∘∙ C.projection)
  t = I.s ∘∙ (C.q ∘∙ C.projection)
  abstract
    reads : ∣ t ∣₂ ≡ SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ m ∣₂)
    reads = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63)
      (funExt λ y → sym (cancel 63 (fst C.third (fst C.p (fst y))) (fst t y)
        (λ i → snd y i (5 , tt)))))
