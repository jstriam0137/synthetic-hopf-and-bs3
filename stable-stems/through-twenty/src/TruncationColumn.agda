{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TruncationColumn where

-- Restricting along the truncation unit gives an equivalence up
-- to the stated level and an embedding one degree higher.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Functions.Embedding using (isEmbedding; Embedding-into-hLevel→hLevel)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as P
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import PointedEmbedding using (based; based-embedding)
open import ColumnShift using (Connected)
import OddJames

module On (X : Pointed₀) (n : ℕ) (Z : Pointed₀) where
  K = T.hLevelTrunc∙ (suc n) X
  η : typ X → typ K
  η = T.∣_∣ₕ
  restrict : (K →∙ Z) → X →∙ Z
  restrict = based (pt X) η Z

  module At (h : isOfHLevel (suc n) (typ Z)) where
    extend : (X →∙ Z) → K →∙ Z
    extend f = T.rec h (fst f) , snd f

    abstract
      equivalence : isEquiv restrict
      equivalence = isoToIsEquiv (iso restrict extend (λ _ → refl)
        λ g → ΣPathP (funExt (T.elim (λ x → isOfHLevelPath _ h _ _) λ _ → refl) , refl))

  module Above (h : isOfHLevel (2 + n) (typ Z)) where
    private
      pull : (typ K → typ Z) → typ X → typ Z
      pull g x = g (η x)
      path : (g k : typ K → typ Z) → pull g ≡ pull k → g ≡ k
      path g k p = funExt (T.elim (λ x → h (g x) (k x)) (funExt⁻ p))

    abstract
      embedding : isEmbedding restrict
      embedding = based-embedding (pt X) η Z λ g k →
        isoToIsEquiv (iso (cong pull) (path g k) (λ _ → refl)
          (λ p → cong funExt (funExt (T.elim
            (λ x → isOfHLevelPath _ (h (g x) (k x)) _ _) λ _ → refl))))

abstract
  connected-sub : {Y Z : Type} (f : Y → Z) (y : Y) → isEmbedding f → Connected Z → Connected Y
  connected-sub f y e c = S.∣ y ∣₂ , S.elim (λ _ → S.isSetPathImplicit) λ u →
    Iso.inv S.PathIdTrunc₀Iso (P.map (invEq (_ , e y u))
      (Iso.fun S.PathIdTrunc₀Iso (isContr→isProp c S.∣ f y ∣₂ S.∣ f u ∣₂)))

  to-set : {Y : Type} → isConnected 2 Y → Connected Y
  to-set {Y} c = T.rec S.squash₂ S.∣_∣₂ (fst c) ,
    S.elim (λ _ → S.isSetPathImplicit) λ y → cong (T.rec S.squash₂ S.∣_∣₂) (snd c T.∣ y ∣ₕ)

module Integral (n : ℕ) (A : AbGroup ℓ-zero) where
  d = suc n
  X = S₊∙ d
  K = coHomK-ptd d
  Z = EM∙ A (suc d)
  sphere = cong (λ j → X →∙ EM∙ A j) (sym (+-suc d 0 ∙ cong suc (+-zero d))) ∙ OddJames.On.sphere A d 1
  private module B = On X (suc d) Z

  abstract
    connected : Connected (K →∙ Z)
    connected = connected-sub B.restrict (const∙ _ _)
      (B.Above.embedding (hLevelEM A (suc d)))
      (subst Connected (sym sphere) (to-set (isConnectedEM {G' = A} 1)))

    groupoid : isGroupoid (K →∙ Z)
    groupoid = Embedding-into-hLevel→hLevel 2
      (B.restrict , B.Above.embedding (hLevelEM A (suc d)))
      (subst isGroupoid (sym sphere) (hLevelEM A 1))
