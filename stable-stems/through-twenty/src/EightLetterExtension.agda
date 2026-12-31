{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterExtension where

-- The two summands of the comparison for ΩS¹³ × S⁸. A family constant
-- on S⁵ extends constantly. A product with the S⁸ generator extends
-- uniquely after currying the K(ℤ,16) factor as a pointed map.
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
private module W = JamesWordClasses.At 6
open import EightLetterRestriction using (U; V; encode; one; module Extend)

module On (A : AbGroup ℓ-zero) where
  module Constant (n : ℕ) where
    private
      module E = Extend A n
      e = Iso-EM-ΩEM+1 {G = A} n

      collapse : (a : EM A n) (x : S₊ 9) → E.read (λ _ → a) x ≡ 0ₖ {G = A} (suc n)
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
    σ = toSusp (S₊∙ 8)
    linear : U → coHomK 8
    linear w = W.linear (fst encode w)
    at-unit : (x : S₊ 8) → linear (σ x) ≡ T.∣ x ∣ₕ
    at-unit x = cong W.linear (one x) ∙ W.one x
    module E = Extend A 24
    Z = coHomK-ptd 16
    Y = EM∙ A 24

    below : isProp (Z →∙ EM∙ A 15)
    below u v = →∙Homogeneous≡ (isHomogeneousEM {G = A} 15) (funExt λ x →
        cong (T.rec (hLevelEM A 15) (fst u)) (isContr→isProp (isConnectedKn 15) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
      ∙ snd u ∙ sym (snd v)
      ∙ cong (T.rec (hLevelEM A 15) (fst v)) (isContr→isProp (isConnectedKn 15) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

    level : isOfHLevel 10 (Z →∙ Y)
    level = isOfHLevel→∙EM 23 8 (isOfHLevel→∙EM 22 7 (isOfHLevel→∙EM 21 6 (isOfHLevel→∙EM 20 5 (isOfHLevel→∙EM 19 4 (isOfHLevel→∙EM 18 3 (isOfHLevel→∙EM 17 2 (isOfHLevel→∙EM 16 1 (isOfHLevel→∙EM 15 0 below))))))))

  module Product (f : coHomK-ptd 24 →∙ Y) where
    private
      multiply : coHomK 8 → Z →∙ Y
      fst (multiply x) z = fst f (x ⌣ₖ z)
      snd (multiply x) = cong (fst f) (⌣ₖ-0ₖ 8 16 x) ∙ snd f

      l r : U → Z →∙ Y
      fst (l w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
      snd (l w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
        ∙ Constant.constant 24 (pt Y) w
      r w = multiply (linear w)

      abstract
        agree : l ≡ r
        agree = isoFunInjective (elim.isIsoPrecompose σ 10 (λ _ → (Z →∙ Y) , level)
          (isConnectedFunSubtr 10 6 σ (isConnectedσ 7 (sphereConnected 8)))) l r
          (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} 24)
            (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
            ∙ cong multiply (sym (at-unit x)))

    mixed : (h : U → V) (c : V → coHomK 16) →
      E.compare h (λ v x → fst f (_⌣ₖ_ {n = 8} T.∣ x ∣ₕ (c v)))
        ≡ (λ w → fst f (linear w ⌣ₖ c (h w)))
    mixed h c = funExt λ w → cong (λ g → fst (g w) (c (h w))) agree
