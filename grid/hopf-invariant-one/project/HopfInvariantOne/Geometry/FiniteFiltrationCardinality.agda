{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.FiniteFiltrationCardinality where

-- A finite filtration bound using the actual first cohomology boundary.
-- X 0 and X 1 can be the initial point; repeat the terminal space with
-- identity maps after the last stage. Zero and injective end restrictions
-- remove the two endpoint factors.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; ·-assoc; ·-identityˡ; ·-identityʳ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-·ʳ; ≤-trans; ≤-refl)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv; isContr→card≡1)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd; Σ≡Prop)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (Ker)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyExact as H
import HopfInvariantOne.Geometry.FiniteFiltrationCardStep as Step

module At (G : AbGroup ℓ-zero) (n : ℕ) (X : ℕ → Pointed₀) (i : (j : ℕ) → X j →∙ X (suc j))
  (V : AbGroup ℓ-zero) (ρ : (j : ℕ) → AbGroupHom V (coHomRedGr (suc n) G (X (suc j))))
  (compatible : (j : ℕ) (v : V .fst) → H.Exact.restriction (i (suc j)) G (suc n) .fst (ρ (suc j) .fst v) ≡ ρ j .fst v) where
  d = suc n
  module S (j : ℕ) = Step.At G n (i j) (i (suc j)) (i (suc (suc j))) V (ρ (suc j)) using (K; before; module Size; module L)
  H₁ : ℕ → AbGroup ℓ-zero
  H₁ j = S.L.C.Homology j
  module Finite (v : isFinSet (V .fst)) (stage : (j : ℕ) → isFinSet (coHomRedGr d G (X (suc j)) .fst))
    (page : (j : ℕ) → isFinSet (H₁ j .fst)) where
    kernel : (j : ℕ) → isFinSet (Ker (ρ j))
    kernel j = isFinSetFiber (_ , v) (_ , stage j) (ρ j .fst) _
    remaining : ℕ → ℕ
    remaining j = card (_ , kernel j)
    bound : ℕ → ℕ → ℕ
    bound j zero = 1
    bound j (suc k) = bound (suc j) k · card (_ , page j)

    private
      adjacent : (j : ℕ) → remaining j ≤ remaining (suc j) · card (_ , page j)
      adjacent j = subst (λ h → h ≤ remaining (suc j) · card (_ , page j)) equality (S.Size.upper j previous (stage (suc j)) (kernel (suc j)) (page j) ext)
        where
        same : S.K j .fst ≃ Ker (ρ j)
        same = Σ-cong-equiv-snd λ a → pathToEquiv (λ k → compatible j a k ≡ 0ₕ∙ d)
        previous = isFinSetFiber (_ , v) (_ , stage j) (S.before j .fst) _
        equality = cardEquiv (_ , previous) (_ , kernel j) PT.∣ same ∣₁
        ext = λ a → PT.∣ ρ (suc (suc j)) .fst a , compatible (suc j) a ∣₁

    end : ℕ → ℕ → ℕ
    end j zero = j
    end j (suc k) = end (suc j) k

    interval : (j k : ℕ) → remaining j ≤ remaining (end j k) · bound j k
    interval j zero = subst (remaining j ≤_) (sym (·-identityʳ (remaining j))) ≤-refl
    interval j (suc k) = ≤-trans (adjacent j)
      (subst (remaining (suc j) · card (_ , page j) ≤_)
        (sym (·-assoc (remaining (end (suc j) k)) (bound (suc j) k) (card (_ , page j))))
        (≤-·ʳ {k = card (_ , page j)} (interval (suc j) k)))

    total : (k : ℕ) → ((a : V .fst) → ρ 0 .fst a ≡ 0ₕ∙ d)
      → isContr (Ker (ρ (end 0 k))) → card (_ , v) ≤ bound 0 k
    total k initial terminal = subst2 _≤_
      (cardEquiv (_ , kernel 0) (_ , v) PT.∣ isoToEquiv start ∣₁)
      (cong (_· bound 0 k) (isContr→card≡1 (_ , kernel (end 0 k)) terminal) ∙ ·-identityˡ (bound 0 k))
      (interval 0 k)
      where
      start : Iso (Ker (ρ 0)) (V .fst)
      Iso.fun start = fst
      Iso.inv start a = a , initial a
      Iso.sec start a = refl
      Iso.ret start x = Σ≡Prop (λ _ → ST.squash₂ _ _) refl
