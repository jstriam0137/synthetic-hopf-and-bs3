{-# OPTIONS --safe --cubical --guardedness #-}
module CohomologyEmbedding where

-- A cohomology test for restriction along a map. In degree n the
-- components only need to inject, while every lower degree must agree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Functions.Embedding using (isEmbedding; injEmbedding; isEmbedding→Inj; isEquiv→isEmbedding)
open import Cubical.Functions.Surjection using (isSurjection; isEmbedding×isSurjection→isEquiv)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; isHomogeneousEM)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S

private
  pull : {X Y : Type₀} (f : X → Y) (Z : Type₀) → (Y → Z) → X → Z
  pull f Z s x = s (f x)

  dependent : {X Y : Type₀} (f : X → Y) (P : Y → Type₀) →
    ((y : Y) → P y) → ((x : X) → P (f x))
  dependent f P s x = s (f x)

  module Components {D C : Type₀} (r : D → C) where
    Injective = (x y : S.∥ D ∥₂) → S.map r x ≡ S.map r y → x ≡ y

    onto : isEquiv (S.map r) → isSurjection r
    onto e y = S.elim
      {B = λ x → S.map r x ≡ S.∣ y ∣₂ → T.∥ fiber r y ∥₁}
      (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
      (λ x p → T.map (x ,_) (Iso.fun S.PathIdTrunc₀Iso p))
      (invEq (S.map r , e) S.∣ y ∣₂) (secEq (S.map r , e) S.∣ y ∣₂)

    paths : Injective → (x y : D) → r x ≡ r y → T.∥ x ≡ y ∥₁
    paths inj x y p = Iso.fun S.PathIdTrunc₀Iso
      (inj S.∣ x ∣₂ S.∣ y ∣₂ (cong S.∣_∣₂ p))

    base : isSet D → isSet C → Injective → isEmbedding r
    base d c inj = injEmbedding c λ {x} {y} p → T.rec (d x y) (λ q → q) (paths inj x y p)

    -- Once a target path is supplied its two source endpoints merely
    -- coincide. Contractibility of the path fibre is a proposition.
    step : Injective → ((x : D) → isEquiv (cong {x = x} {y = x} r)) → isEmbedding r
    equiv-proof (step inj loops x y) p = T.rec isPropIsContr
      (λ q → equiv-proof (subst (λ z → isEquiv (cong {x = x} {y = z} r)) q (loops x)) p)
      (paths inj x y p)

    promote : isEquiv (S.map r) → (Injective → isEmbedding r) → isEquiv r
    promote e b = isEmbedding×isSurjection→isEquiv
      (b (isEmbedding→Inj (isEquiv→isEmbedding e)) , onto e)

module On {X Y : Type₀} (f : X → Y) (A : AbGroup ℓ-zero) where
  R : (n : ℕ) → (Y → EM A n) → X → EM A n
  R n = pull f (EM A n)
  H : (n : ℕ) → S.∥ (Y → EM A n) ∥₂ → S.∥ (X → EM A n) ∥₂
  H n = S.map (R n)
  Injective : ℕ → Type₀
  Injective n = Components.Injective (R n)

  All : ℕ → Type₀
  All zero = isEquiv (H zero)
  All (suc n) = All n × isEquiv (H (suc n))

  Test : ℕ → Type₀
  Test zero = Injective zero
  Test (suc n) = All n × Injective (suc n)

  private
    -- Homogeneity identifies all loop families with the coefficient
    -- space in the preceding degree, including at nonconstant maps.
    loops : (n : ℕ) → isEquiv (R n) → (g : Y → EM A (suc n)) →
      isEquiv (cong {x = g} {y = g} (R (suc n)))
    loops n e g = isoToIsEquiv (compIso start (compIso middle end))
      where
      r = R (suc n)
      P : Y → Type₀
      P y = g y ≡ g y
      move : (λ (_ : Y) → EM A n) ≡ P
      move = funExt λ y → isoToPath (Iso-EM-ΩEM+1 {G = A} n)
        ∙ cong (λ Z → typ (Ω Z)) (isHomogeneousEM {G = A} (suc n) (g y))
      start : Iso (g ≡ g) ((y : Y) → P y)
      start = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)
      middle : Iso ((y : Y) → P y) ((x : X) → P (f x))
      middle = equivToIso (dependent f P , subst (λ Q → isEquiv (dependent f Q)) move e)
      end : Iso ((x : X) → P (f x)) (r g ≡ r g)
      end = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)

    first : Injective zero → isEmbedding (R zero)
    first = Components.base (R zero) (isSetΠ λ _ → hLevelEM A zero)
      (isSetΠ λ _ → hLevelEM A zero)

  equivalence : (n : ℕ) → All n → isEquiv (R n)
  equivalence zero e = Components.promote (R zero) e first
  equivalence (suc n) (prev , e) = Components.promote (R (suc n)) e λ inj →
    Components.step (R (suc n)) inj (loops n (equivalence n prev))

  embed : (n : ℕ) → Test n → isEmbedding (R n)
  embed zero = first
  embed (suc n) (prev , inj) = Components.step (R (suc n)) inj (loops n (equivalence n prev))
