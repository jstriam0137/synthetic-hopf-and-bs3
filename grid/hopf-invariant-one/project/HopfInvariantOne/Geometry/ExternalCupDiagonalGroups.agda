{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ExternalCupDiagonalGroups where

-- Actual component spaces in the finite-product Whitehead test.
-- In homotopy degree k only the coefficient factors K(G,k) survive.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr'; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1∙; EM≃ΩEM+1; isConnectedEM)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map; raise)
open import HopfInvariantOne.Geometry.IteratedCoefficientEquivalence using (lift-equiv; raise-equiv)

private
  iterated-contractible : (k : ℕ) (X : Pointed₀) → isContr (typ X) → isContr (typ (Loops k X))
  iterated-contractible zero X c = c
  iterated-contractible (suc k) X c = iterated-contractible k (Ω X) (isContr→isContrPath c _ _)

  truncated : {X Y : Type₀} → X ≃ Y → ST.∥ X ∥₂ ≃ ST.∥ Y ∥₂
  truncated e = isoToEquiv (ST.setTruncIso (equivToIso e))

module At (G : AbGroup ℓ-zero) where
  Group : ℕ → ℕ → Type₀
  Group k p = ST.∥ typ (Loops k (EM∙ G p)) ∥₂

  step : (k p : ℕ) → Group k p ≃ Group (suc k) (suc p)
  step k p = truncated (lift-map k (EM→ΩEM+1∙ p) .fst , lift-equiv k (EM→ΩEM+1∙ p) (EM≃ΩEM+1 p .snd))

  diagonal : (k : ℕ) → G .fst ≃ Group k k
  diagonal k = compEquiv (invEquiv (ST.setTruncIdempotent≃ (AbGroupStr.is-set (G .snd))))
    (truncated (raise (EM∙ G) EM→ΩEM+1∙ k .fst , raise-equiv (EM∙ G) EM→ΩEM+1∙ (λ n → EM≃ΩEM+1 n .snd) k))

  off-diagonal : (k p : ℕ) → (k ≡ p → ⊥) → isContr (Group k p)
  off-diagonal zero zero neq = Empty.rec (neq refl)
  off-diagonal zero (suc p) neq = ST.∣ 0ₖ (suc p) ∣₂ , ST.elim (λ _ → ST.isSetPathImplicit) λ a →
    PT.rec (ST.squash₂ _ _) (cong ST.∣_∣₂) (Iso.inv propTruncTrunc1Iso
      (isConnectedPath 1 (isConnectedSubtr' p 2 (isConnectedEM (suc p))) (0ₖ (suc p)) a .fst))
  off-diagonal (suc k) zero neq = ST.∣ ctr .fst ∣₂ , ST.elim (λ _ → ST.isSetPathImplicit) (λ a → cong ST.∣_∣₂ (ctr .snd a))
    where ctr = iterated-contractible k (Ω (EM∙ G 0)) (refl , AbGroupStr.is-set (G .snd) _ _ refl)
  off-diagonal (suc k) (suc p) neq = isOfHLevelRespectEquiv 0 (step k p) (off-diagonal k p (λ w → neq (cong suc w)))
