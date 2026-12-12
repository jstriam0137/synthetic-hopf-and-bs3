{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridFinite where

-- Small, structural finite searches.  No list of grid cells is generated.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.FinData as F
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Relation.Nullary using (Dec; yes; no)

all-fin-dec : ∀ {ℓ} {n : ℕ} (P : F.Fin n → Type ℓ) →
  ((i : F.Fin n) → Dec (P i)) → Dec ((i : F.Fin n) → P i)
all-fin-dec {n = zero} P d = yes λ ()
all-fin-dec {n = suc n} P d with d F.zero | all-fin-dec (λ i → P (F.suc i)) (λ i → d (F.suc i))
... | yes p | yes q = yes λ { F.zero → p ; (F.suc i) → q i }
... | no p | _ = no λ h → p (h F.zero)
... | _ | no q = no λ h → q (λ i → h (F.suc i))

all-bool-dec : ∀ {ℓ} (P : Bool → Type ℓ) →
  ((b : Bool) → Dec (P b)) → Dec ((b : Bool) → P b)
all-bool-dec P d with d false | d true
... | yes p | yes q = yes λ { false → p ; true → q }
... | no p | _ = no λ h → p (h false)
... | _ | no q = no λ h → q (h true)

Choices : ℕ → Type₀
Choices n = F.Fin n → Bool

cons-choice : {n : ℕ} → Bool → Choices n → Choices (suc n)
cons-choice b v F.zero = b
cons-choice b v (F.suc i) = v i

cons-choice-eta : {n : ℕ} (v : Choices (suc n)) →
  cons-choice (v F.zero) (λ i → v (F.suc i)) ≡ v
cons-choice-eta v = funExt λ { F.zero → refl ; (F.suc i) → refl }

-- This decision procedure recurses on the number of coordinates.  It is
-- generic source code; normalization is demanded only when a concrete
-- decision is evaluated.
all-choices-dec : ∀ {ℓ} {n : ℕ} (P : Choices n → Type ℓ) →
  ((v : Choices n) → Dec (P v)) → Dec ((v : Choices n) → P v)
all-choices-dec {n = zero} P d with d (λ ())
... | yes p = yes λ v → subst P (funExt λ ()) p
... | no p = no λ h → p (h (λ ()))
all-choices-dec {n = suc n} P d with
  all-bool-dec (λ b → (v : Choices n) → P (cons-choice b v))
    (λ b → all-choices-dec (λ v → P (cons-choice b v)) (λ v → d (cons-choice b v)))
... | yes h = yes λ v → subst P (cons-choice-eta v) (h (v F.zero) (λ i → v (F.suc i)))
... | no h = no λ k → h (λ b v → k (cons-choice b v))
