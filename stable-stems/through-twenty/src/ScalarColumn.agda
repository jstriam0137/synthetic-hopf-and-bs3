{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ScalarColumn where

-- Transport any unit integer multiplier to coefficients of bounded exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
open import CohomologyCoordinates using (Coordinates; realize; module With)
open import StemSeven.TorsionTransfer using (Inverse)
open import LoopDetection using (Killed)
open import StemSeven.JamesPowers using (mul; mulK; represented)
import WordDiagonal
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Data.Nat using (_+_)

module On (l : ℕ) (letters : isConnectedFun (4 + l) (toSusp (S₊∙ (2 + l)))) (U : Type₀) (A : AbGroup ℓ-zero) where
  private
    module M = WordDiagonal.On.M l letters A

    scalar : (n k : ℕ) (f : coHomK-ptd (suc n) →∙ EM∙ A (suc n)) (x : coHomK (suc n)) →
      fst f (mulK (suc k) x) ≡ M.scale k (suc n) (fst f x)
    scalar n zero f x = cong (fst f) (rUnitₖ (suc n) x)
    scalar n (suc k) f x = With.At.add A n f x (mulK (suc k) x)
      ∙ cong (_+ₖ_ {G = A} {suc n} (fst f x)) (scalar n k f x)

  abstract
    by-coefficient : (n k p : ℕ) {X : Type₀} (f : X → S.∥ (U → EM A (suc n)) ∥₂)
      (g : (coHomK-ptd (suc n) →∙ EM∙ A (suc n)) → X)
      (u : U → coHomK (suc n)) → Killed p (AbGroup→Group A) → Inverse p (suc k) →
      isEquiv g → Coordinates (suc n) u (EM∙ A (suc n)) →
      ((w : coHomK-ptd (suc n) →∙ EM∙ A (suc n)) →
        f (g w) ≡ S.map (fst w ∘_) (mul (suc k) S.∣ u ∣₂)) → isEquiv f
    by-coefficient n k p f g u h t i o q = rCancelIsEquiv f g
      (subst isEquiv (sym (funExt λ w → q w
        ∙ cong (S.map (fst w ∘_)) (represented (suc n) (suc k) u)
        ∙ cong S.∣_∣₂ (funExt λ x → scalar n k w (u x))))
        (snd (compEquiv (realize (suc n) u (EM∙ A (suc n)) , o)
          (_ , M.By.classes k (suc n) U p h t)))) i
