{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.DimensionFibrations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.Cellular.HomotopyDimension

private
  variable
    ℓA ℓB ℓP : Level

dimension-proposition : {A : Type ℓA} {d : ℕ} → isProp (Dimension ℓP d A)
dimension-proposition = isPropΠ2 λ _ _ → PT.squash₁

connected-from-paths : {A : Type ℓA} (n : ℕ)
  → PT.∥ A ∥₁ → ((a b : A) → isConnected n (a ≡ b))
  → isConnected (suc n) A
connected-from-paths {A = A} n inh paths = PT.rec isPropIsContr center-at inh
  where
  center-at : A → isConnected (suc n) A
  center-at a = Trunc.∣ a ∣ₕ ,
    Trunc.elim (λ _ → isOfHLevelPath (suc n) (Trunc.isOfHLevelTrunc (suc n)) _ _)
      (λ b → Iso.inv (Trunc.PathIdTruncIso n) (fst (paths a b)))

-- Section-space connectivity drops by at most the dimension. This proof
-- inducts over connectivity and keeps the whole dependent function path.
sections-connected : {A : Type ℓA} (d n : ℕ)
  → Dimension ℓP d A → (P : A → Type ℓP)
  → ((a : A) → isConnected (n + suc d) (P a))
  → isConnected (suc n) ((a : A) → P a)
sections-connected d zero dim P con =
  isOfHLevelRespectEquiv 0 (isoToEquiv Trunc.propTruncTrunc1Iso)
    (inhProp→isContr (dim P con) PT.squash₁)
sections-connected d (suc n) dim P con =
  connected-from-paths (suc n)
    (dim P (λ a → isConnectedSubtr (suc d) (suc n) (con a)))
    (λ f g → isConnectedRetractFromIso (suc n)
      (equivToIso (invEquiv funExtEquiv))
      (sections-connected d n dim (λ a → f a ≡ g a)
        (λ a → isConnectedPath (n + suc d) (con a) (f a) (g a))))

sigma-dimension : {A : Type ℓA} {B : A → Type ℓB} (d e : ℕ)
  → Dimension (ℓ-max ℓB ℓP) d A → ((a : A) → Dimension ℓP e (B a))
  → Dimension ℓP (d + e) (Σ A B)
sigma-dimension {A = A} {B = B} d e base fibers P con =
  PT.map (λ s z → s (fst z) (snd z))
    (base (λ a → (b : B a) → P (a , b))
      (λ a → sections-connected e d (fibers a) (λ b → P (a , b))
        (λ b → subst (λ k → isConnected k (P (a , b)))
          (sym (+-suc d e)) (con (a , b)))))
