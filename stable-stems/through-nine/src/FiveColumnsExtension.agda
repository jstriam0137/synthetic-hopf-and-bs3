{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveColumnsExtension where

-- The two summands of the comparison for ΩS⁹ × S⁴. A family constant
-- on S⁴ extends constantly. A product with the S⁴ generator extends
-- uniquely after currying the K(ℤ,8) factor as a pointed map.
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
open import StemSeven.NineRunClass using (at-unit)
open import StemSeven.LoopPower using (linear)
open import FiveRestriction using (U; V; module Extend)

module On (A : AbGroup ℓ-zero) where
  module Constant (n : ℕ) where
    private
      module E = Extend A n
      e = Iso-EM-ΩEM+1 {G = A} n

      collapse : (a : EM A n) (x : S₊ 5) → E.read (λ _ → a) x ≡ 0ₖ {G = A} (suc n)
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
    σ = toSusp (S₊∙ 4)
    module E = Extend A 12
    Z = coHomK-ptd 8
    Y = EM∙ A 12

    below : isProp (Z →∙ EM∙ A 7)
    below u v = →∙Homogeneous≡ (isHomogeneousEM {G = A} 7) (funExt λ x →
        cong (T.rec (hLevelEM A 7) (fst u)) (isContr→isProp (isConnectedKn 7) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
      ∙ snd u ∙ sym (snd v)
      ∙ cong (T.rec (hLevelEM A 7) (fst v)) (isContr→isProp (isConnectedKn 7) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

    level : isOfHLevel 6 (Z →∙ Y)
    level = isOfHLevel→∙EM 11 4 (isOfHLevel→∙EM 10 3 (isOfHLevel→∙EM 9 2
      (isOfHLevel→∙EM 8 1 (isOfHLevel→∙EM 7 0 below))))

  module Product (f : coHomK-ptd 12 →∙ Y) where
    private
      multiply : coHomK 4 → Z →∙ Y
      fst (multiply x) z = fst f (x ⌣ₖ z)
      snd (multiply x) = cong (fst f) (⌣ₖ-0ₖ 4 8 x) ∙ snd f

      l r : U → Z →∙ Y
      fst (l w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
      snd (l w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
        ∙ Constant.constant 12 (pt Y) w
      r w = multiply (linear w)

      abstract
        agree : l ≡ r
        agree = isoFunInjective (elim.isIsoPrecompose σ 6 (λ _ → (Z →∙ Y) , level)
          (isConnectedFunSubtr 6 2 σ (isConnectedσ 3 (sphereConnected 4)))) l r
          (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} 12)
            (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
            ∙ cong multiply (sym (at-unit x)))

    mixed : (h : U → V) (c : V → coHomK 8) →
      E.compare h (λ v x → fst f (_⌣ₖ_ {n = 4} T.∣ x ∣ₕ (c v)))
        ≡ (λ w → fst f (linear w ⌣ₖ c (h w)))
    mixed h c = funExt λ w → cong (λ g → fst (g w) (c (h w))) agree
