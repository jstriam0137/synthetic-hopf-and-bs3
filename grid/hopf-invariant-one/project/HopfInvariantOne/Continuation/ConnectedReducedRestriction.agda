{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.ConnectedReducedRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST

-- This includes reduced degree zero. Factoring through the actual
-- truncation uses its contraction and the point of the original map.
module At {ℓ ℓ′ : Level} (X : Pointed ℓ) (G : AbGroup ℓ′) (d : ℕ)
  (connected : isConnected (2 + d) (typ X)) where
  private
    null : (u : X →∙ EM∙ G d) → u ≡ const∙ X (EM∙ G d)
    null u = →∙Homogeneous≡ (isHomogeneousEM d) (funExt λ x →
      cong (T.rec (hLevelEM G d) (u .fst))
        (isContr→isProp connected T.∣ x ∣ₕ T.∣ pt X ∣ₕ) ∙ u .snd)
  contractible : isContr (coHomRed d G X)
  contractible = 0ₕ∙ d , ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂ (sym (null u))

  restriction : {Y : Pointed ℓ} (f : Y →∙ X) (u : coHomRed d G X) →
    coHomFun∙ d f u ≡ 0ₕ∙ d
  restriction {Y} f = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ST.∣_∣₂ (cong (_∘∙ f) (null u) ∙ →∙Homogeneous≡ (isHomogeneousEM d) refl)
