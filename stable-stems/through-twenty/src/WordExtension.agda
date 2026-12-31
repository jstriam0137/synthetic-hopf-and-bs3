{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module WordExtension where

-- The constant and mixed columns of the comparison can be read on
-- one letter after currying. The parameter space V is independent of
-- the loop sphere, so the lemma applies to both Hopf maps and powers.
-- Restrict extension of a product to the diagonal. Its second
-- factor may be any integral class of positive degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected using (module elim; isConnectedFun; isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Homotopy.Loopspace using (Ω)
import SuspensionRestriction as R

module On (l : ℕ) (letters : isConnectedFun (4 + l) (toSusp (S₊∙ (2 + l))))
  (V : Type₀) (c : isConnected 3 V) (A : AbGroup ℓ-zero) where
  d = 2 + l
  X = S₊∙ d
  U = typ (Ω (S₊∙ (suc d)))
  open R.On X V c using (module Extend)
  module Constant (n : ℕ) where
    private
      module E = Extend A n
      e = Iso-EM-ΩEM+1 {G = A} n

      collapse : (a : EM A n) (x : S₊ (suc d)) → E.read (λ _ → a) x ≡ 0ₖ {G = A} (suc n)
      collapse a north = refl
      collapse a south = sym (Iso.fun e a)
      collapse a (merid x i) j = Iso.fun e a (i ∧ ~ j)

    abstract
      constant : (a : EM A n) (w : U) → E.extend (λ _ → a) w ≡ a
      constant a w = cong (Iso.inv e)
        (cong (_∙ Iso.fun e a) (λ i j → collapse a (w j) i) ∙ sym (lUnit _)) ∙ Iso.ret e a

  module Product (k : ℕ)
    (u : U → coHomK d) (at-unit : (x : S₊ d) → u (toSusp X x) ≡ T.∣ x ∣ₕ)
    (pair : coHomK d → coHomK (2 + k) → coHomK (d + (2 + k)))
    (nil : (x : coHomK d) → pair x (pt (coHomK-ptd (2 + k))) ≡ pt (coHomK-ptd (d + (2 + k))))
    (f : coHomK-ptd (d + (2 + k)) →∙ EM∙ A (d + (2 + k))) where
    private
      n = 2 + k
      m = d + n
      module E = Extend A m
      Z = coHomK-ptd n
      Y = EM∙ A m
      σ = toSusp X
      below : isProp (Z →∙ EM∙ A (suc k))
      below r s = →∙Homogeneous≡ (isHomogeneousEM {G = A} (suc k)) (funExt λ x →
          cong (T.rec (hLevelEM A (suc k)) (fst r)) (isContr→isProp (isConnectedKn (suc k)) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
        ∙ snd r ∙ sym (snd s)
        ∙ cong (T.rec (hLevelEM A (suc k)) (fst s)) (isContr→isProp (isConnectedKn (suc k)) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

      raise : (r : ℕ) → isOfHLevel (suc r) (Z →∙ EM∙ A (r + suc k))
      raise zero = below
      raise (suc r) = isOfHLevel→∙EM (r + suc k) r (raise r)

      level : isOfHLevel (2 + d) (Z →∙ Y)
      level = subst (λ q → isOfHLevel (2 + d) (Z →∙ EM∙ A q)) (sym (+-suc d (suc k))) (raise (suc d))

      multiply : coHomK d → Z →∙ Y
      fst (multiply x) z = fst f (pair x z)
      snd (multiply x) = cong (fst f) (nil x) ∙ snd f

      left right : U → Z →∙ Y
      fst (left w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
      snd (left w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
        ∙ Constant.constant m (pt Y) w
      right w = multiply (u w)

      abstract
        agree : left ≡ right
        agree = isoFunInjective (elim.isIsoPrecompose σ (2 + d) (λ _ → (Z →∙ Y) , level)
          letters) left right
          (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} m)
            (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
            ∙ cong multiply (sym (at-unit x)))

    mixed : (a : U → coHomK n) →
      (λ w → E.extend (λ x → fst f (pair T.∣ x ∣ₕ (a w))) w)
        ≡ (λ w → fst f (pair (u w) (a w)))
    mixed a = funExt λ w → cong (λ g → fst (g w) (a w)) agree
