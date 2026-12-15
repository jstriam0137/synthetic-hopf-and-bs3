{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedExtension where

-- The two summands in the comparison. A constant family in the
-- sphere variable extends constantly. A product with the bottom
-- class extends uniquely by Freudenthal after currying its other
-- factor as a based map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Transport using (substComposite; transport⁻Transport)
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
import Cubical.HITs.Truncation as T
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as JL
open import Cubical.Homotopy.Connected using (module elim; isConnectedSubtr)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import JamesThreeLetterProduct using (linear)
open import StemSeven.WordCoordinates using (encode)
open import JamesRestriction using (U; V; module Extend)

module On (A : AbGroup ℓ-zero) where
  module Constant (n : ℕ) where
    private
      module E = Extend A n
      e = Iso-EM-ΩEM+1 {G = A} n

      -- All meridians have the same image, so they can be contracted
      -- simultaneously, holding the north pole fixed.
      collapse : (a : EM A n) (x : S₊ 3) → E.read (λ _ → a) x ≡ 0ₖ {G = A} (suc n)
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
    X = S₊∙ 2
    σ = toSusp X
    conn = isConnectedSubtr 2 1 (sphereConnected 2)
    code = JL.Code X conn
    meridian : (x : S₊ 2) (w : J.James X) → subst code (merid x) w ≡ x J.∷ w
    meridian x w = uaβ (_ , JL.isEquiv∷ X conn x) w

    singleton : (x : S₊ 2) → fst encode (σ x) ≡ x J.∷ J.[]
    singleton x = substComposite code (merid x) (sym (merid (ptSn 2))) J.[]
      ∙ cong (subst code (sym (merid (ptSn 2)))) (meridian x J.[]
        ∙ J.unit (x J.∷ J.[]) ∙ sym (meridian (ptSn 2) _))
      ∙ transport⁻Transport (cong code (merid (ptSn 2))) _

    bottom : (x : S₊ 2) → linear (fst encode (σ x)) ≡ T.∣ x ∣ₕ
    bottom x = cong linear (singleton x) ∙ rUnitₖ 2 T.∣ x ∣ₕ

  module Product (n : ℕ) (f : coHomK-ptd (suc (suc (suc n))) →∙ EM∙ A (suc (suc (suc n)))) where
    private
      d = suc n
      m = suc (suc d)
      module E = Extend A m
      Z = coHomK-ptd d
      Y = EM∙ A m

      below : isProp (Z →∙ EM∙ A n)
      below u v = →∙Homogeneous≡ (isHomogeneousEM {G = A} n) (funExt λ x →
          cong (T.rec (hLevelEM A n) (fst u)) (isContr→isProp (isConnectedKn n) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
        ∙ snd u ∙ sym (snd v)
        ∙ cong (T.rec (hLevelEM A n) (fst v)) (isContr→isProp (isConnectedKn n) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

      level : isOfHLevel 4 (Z →∙ Y)
      level = isOfHLevel→∙EM (suc d) 2 (isOfHLevel→∙EM d 1 (isOfHLevel→∙EM n 0 below))

      multiply : coHomK 2 → Z →∙ Y
      fst (multiply x) z = fst f (x ⌣ₖ z)
      snd (multiply x) = cong (fst f) (⌣ₖ-0ₖ 2 d x) ∙ snd f

      l r : U → Z →∙ Y
      fst (l w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
      snd (l w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
        ∙ Constant.constant m (pt Y) w
      r w = multiply (linear (fst encode w))

      abstract
        agree : l ≡ r
        agree = isoFunInjective (elim.isIsoPrecompose σ 4 (λ _ → (Z →∙ Y) , level)
          (isConnectedσ 1 (sphereConnected 2))) l r
          (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} m)
            (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
            ∙ cong multiply (sym (bottom x)))

    mixed : (h : U → V) (c : V → coHomK d) →
      E.compare h (λ v x → fst f (_⌣ₖ_ {n = 2} T.∣ x ∣ₕ (c v)))
        ≡ (λ w → fst f (linear (fst encode w) ⌣ₖ c (h w)))
    mixed h c = funExt λ w → cong (λ g → fst (g w) (c (h w))) agree
