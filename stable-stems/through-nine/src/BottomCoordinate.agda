{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BottomCoordinate where

-- An integral coordinate read on a sufficiently connected bottom sphere
-- represents cohomology with arbitrary abelian coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFun; module elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isSet-Sn→∙EM)
open import CohomologyCoordinates using (Coordinates; realize)

module On (k : ℕ) where
  private
    d = suc k
    X = S₊∙ d
    K = coHomK-ptd d

  module At (A : AbGroup ℓ-zero) where
    private
      Y = EM∙ A d

      restrict : Iso (K →∙ Y) (X →∙ Y)
      Iso.fun restrict f = (λ x → fst f T.∣ x ∣ₕ) , snd f
      Iso.inv restrict g = T.rec (hLevelEM A d) (fst g) , snd g
      Iso.sec restrict g = refl
      Iso.ret restrict f = →∙Homogeneous≡ (isHomogeneousEM {G = A} d)
        (funExt (T.elim (λ _ → isOfHLevelPath (2 + d) (hLevelEM A d) _ _) λ _ → refl))

      sphere : Coordinates d T.∣_∣ₕ Y
      sphere = snd (compEquiv (isoToEquiv restrict) (compEquiv
        (invEquiv (S.setTruncIdempotent≃ (isSet-Sn→∙EM A d)))
        (invEquiv (fst (coHom≅coHomRed k A X)))))

    abstract
      read : {Z : Type₀} (i : S₊ d → Z) → isConnectedFun (2 + d) i
        → (u : Z → coHomK d) → ((x : S₊ d) → u (i x) ≡ T.∣ x ∣ₕ) → Coordinates d u Y
      read i c u p = lCancelIsEquiv (S.map (λ f x → f (i x))) (realize d u Y)
        (subst isEquiv (sym (funExt λ f → cong S.∣_∣₂ (funExt λ x → cong (fst f) (p x)))) sphere)
        (isoToIsEquiv (S.setTruncIso (elim.isIsoPrecompose i (2 + d) (λ _ → EM A d , hLevelEM A d) c)))
