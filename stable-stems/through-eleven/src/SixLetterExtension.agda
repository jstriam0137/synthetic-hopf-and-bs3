{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixLetterExtension where

-- The two summands of the comparison for ΩS¹³ × S⁶. A family constant
-- on S⁵ extends constantly. A product with the S⁶ generator extends
-- uniquely after currying the K(ℤ,12) factor as a pointed map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import JamesWordClasses
private module W = JamesWordClasses.At 4
open import SevenRestriction using (U; V; encode; one; module Extend)

module On (A : AbGroup ℓ-zero) where
  module Constant (n : ℕ) where
    private
      module E = Extend A n
      e = Iso-EM-ΩEM+1 {G = A} n

      collapse : (a : EM A n) (x : S₊ 7) → E.read (λ _ → a) x ≡ 0ₖ {G = A} (suc n)
      collapse a north = refl
      collapse a south = sym (Iso.fun e a)
      collapse a (merid x i) j = Iso.fun e a (i ∧ ~ j)

    abstract
      constant : (a : EM A n) (w : U) → E.extend (λ _ → a) w ≡ a
      constant a w = cong (Iso.inv e)
        (cong (_∙ Iso.fun e a) (λ i j → collapse a (w j) i) ∙ sym (lUnit _)) ∙ Iso.ret e a

      pure : (h : U → V) (g : V → EM A n) →
        E.compare h (λ v _ → g v) ≡ (λ w → g (h w))
      pure h g = funExt λ w → constant (g (h w)) w

  private
    σ = toSusp (S₊∙ 6)
    linear : U → coHomK 6
    linear w = W.linear (fst encode w)
    at-unit : (x : S₊ 6) → linear (σ x) ≡ T.∣ x ∣ₕ
    at-unit x = cong W.linear (one x) ∙ W.one x
    module E = Extend A 18
    Z = coHomK-ptd 12
    Y = EM∙ A 18

    below : isProp (Z →∙ EM∙ A 11)
    below u v = →∙Homogeneous≡ (isHomogeneousEM {G = A} 11) (funExt λ x →
        cong (T.rec (hLevelEM A 11) (fst u)) (isContr→isProp (isConnectedKn 11) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
      ∙ snd u ∙ sym (snd v)
      ∙ cong (T.rec (hLevelEM A 11) (fst v)) (isContr→isProp (isConnectedKn 11) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

    level : isOfHLevel 8 (Z →∙ Y)
    level = isOfHLevel→∙EM 17 6 (isOfHLevel→∙EM 16 5 (isOfHLevel→∙EM 15 4 (isOfHLevel→∙EM 14 3
      (isOfHLevel→∙EM 13 2 (isOfHLevel→∙EM 12 1 (isOfHLevel→∙EM 11 0 below))))))

  module Product (f : coHomK-ptd 18 →∙ Y) where
    private
      multiply : coHomK 6 → Z →∙ Y
      fst (multiply x) z = fst f (x ⌣ₖ z)
      snd (multiply x) = cong (fst f) (⌣ₖ-0ₖ 6 12 x) ∙ snd f

      l r : U → Z →∙ Y
      fst (l w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
      snd (l w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
        ∙ Constant.constant 18 (pt Y) w
      r w = multiply (linear w)

      abstract
        agree : l ≡ r
        agree = isoFunInjective (elim.isIsoPrecompose σ 8 (λ _ → (Z →∙ Y) , level)
          (isConnectedFunSubtr 8 4 σ (isConnectedσ 5 (sphereConnected 6)))) l r
          (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} 18)
            (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
            ∙ cong multiply (sym (at-unit x)))

    mixed : (h : U → V) (c : V → coHomK 12) →
      E.compare h (λ v x → fst f (_⌣ₖ_ {n = 6} T.∣ x ∣ₕ (c v)))
        ≡ (λ w → fst f (linear w ⌣ₖ c (h w)))
    mixed h c = funExt λ w → cong (λ g → fst (g w) (c (h w))) agree
