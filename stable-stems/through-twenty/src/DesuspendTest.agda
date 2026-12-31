{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DesuspendTest where

-- Turn a cohomology test on a suspended domain into a test on the
-- original domain. The adjoint of the given map is the detecting map.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
import Cubical.HITs.SetTruncation as ST
open import ColumnShift using (Connected; by-equiv)
open import Cubical.HITs.Susp using (Susp∙; ΩSuspAdjointIso; toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import LoopFullyFaithful

Σ₁ : Pointed₀ → Pointed₀
Σ₁ A = Susp∙ (typ A)
Test : {A B : Pointed₀} → (A →∙ B) → Pointed₀ → Type
Test {B = B} u Z = isEquiv (λ (a : B →∙ Z) → a ∘∙ u)

module Once {X Y : Pointed₀} (u : Σ₁ X →∙ Y) where
  adj : X →∙ Ω Y
  adj = Iso.inv ΩSuspAdjointIso u

  abstract
    down : (Z : Pointed₀) → isEquiv (Ω→ {A = Y} {B = Z}) → Test u Z → Test adj (Ω Z)
    down Z h e = rCancelIsEquiv (_∘∙ adj) Ω→
      (subst isEquiv (funExt λ f → →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ x → Ω→∘ f u (fst (toSuspPointed X) x)))
        (snd (compEquiv ((_∘∙ u) , e) (isoToEquiv (invIso ΩSuspAdjointIso))))) h

    lower : (k : ℕ) (c : isConnected (3 + k) (typ Y))
      (n : ℕ) (A : AbGroup ℓ-zero) → 3 + n ≤ 2 + (suc k + suc k)
      → Test u (EM∙ A (suc n)) → Test adj (EM∙ A n)
    lower k c n A bound e = subst (Test adj) (sym (EM≃ΩEM+1∙ n)) (down (EM∙ A (suc n))
      (LoopFullyFaithful.For.loop k Y c (3 + n) _ bound (hLevelEM A (suc n))) e)

module Four {X Y : Pointed₀} (u : Σ₁ (Σ₁ (Σ₁ (Σ₁ X))) →∙ Y) (c : isConnected 22 (typ Y)) where
  module A₁ = Once u
  module A₂ = Once A₁.adj
  module A₃ = Once A₂.adj
  module A₄ = Once A₃.adj
  τ = A₄.adj
  c₁ = isConnectedPath 21 c (pt Y) (pt Y)
  c₂ = isConnectedPath 20 c₁ refl refl
  c₃ = isConnectedPath 19 c₂ refl refl
  c₄ = isConnectedPath 18 c₃ refl refl

  private
    step : (A : AbGroup ℓ-zero) (k : ℕ) (P : Pointed₀) (c : isConnected (3 + k) (typ P)) (n : ℕ)
      → 3 + n ≤ 2 + (suc k + suc k)
      → Connected (P →∙ EM∙ A (suc n)) → Connected (Ω P →∙ EM∙ A n)
    step A k P cl n b a = subst (λ Z → Connected (Ω P →∙ Z)) (sym (EM≃ΩEM+1∙ n))
      (isOfHLevelRespectEquiv 0
        (ST.map Ω→ , by-equiv _ (LoopFullyFaithful.For.loop k P cl (3 + n) _ b (hLevelEM A (suc n)))) a)

  abstract
    lower : (A : AbGroup ℓ-zero) → Test u (EM∙ A 22) → Test τ (EM∙ A 18)
    lower A h = A₄.lower 16 c₃ 18 A (15 , refl)
      (A₃.lower 17 c₂ 19 A (16 , refl)
        (A₂.lower 18 c₁ 20 A (17 , refl)
          (A₁.lower 19 c 21 A (18 , refl) h)))

    vanish : (A : AbGroup ℓ-zero) → Connected (Y →∙ EM∙ A 23) →
      Connected (Ω (Ω (Ω (Ω Y))) →∙ EM∙ A 19)
    vanish A h = step A 16 _ c₃ 19 (14 , refl)
      (step A 17 _ c₂ 20 (15 , refl)
        (step A 18 _ c₁ 21 (16 , refl)
          (step A 19 _ c 22 (17 , refl) h)))

    later : (A : AbGroup ℓ-zero) → Connected (Y →∙ EM∙ A 24) →
      Connected (Ω (Ω (Ω (Ω Y))) →∙ EM∙ A 20)
    later A h = step A 16 _ c₃ 20 (13 , refl)
      (step A 17 _ c₂ 21 (14 , refl)
        (step A 18 _ c₁ 22 (15 , refl)
          (step A 19 _ c 23 (16 , refl) h)))
