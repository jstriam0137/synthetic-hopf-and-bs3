{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.HigherRebracketing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Nat.Base
open import Cubical.Data.Unit using (Unit*; tt*)
open import SyntheticGeometry.BS3.PathChains

private
  variable
    ℓ ℓ' ℓP : Level

-- This is the stronger recursive Fillers interface of the original
-- supplement: height zero includes the complete contraction, not only
-- a selected point. All later levels retain their own contractions.
Fillers : (height : ℕ) → Type ℓ → Type ℓ
Fillers zero T = isContr T
Fillers (suc n) T = (u v : T) → Fillers n (u ≡ v)

in-contractible : (height : ℕ) {T : Type ℓ} → isContr T → Fillers height T
in-contractible zero h = h
in-contractible (suc n) h u v = in-contractible n (isContr→isContrPath h u v)

normalized-coherent-fillers : {X : Type ℓ} {n : ℕ} {x : X}
  (P : Chain n x → Type ℓ') (value : P (identity-chain n x))
  (height : ℕ) → Fillers height (NormalizedSections P value)
normalized-coherent-fillers P value height =
  in-contractible height (normalized-sections-contractible P value)

Tuple : Type ℓ → ℕ → Type ℓ
Tuple A zero = Unit*
Tuple A (suc n) = Σ[ a ∈ A ] Tuple A n

as-loop-chain : {B : Pointed ℓ} {A : Pointed ℓ'}
  → A ≃∙ ((pt B ≡ pt B) , refl) → (n : ℕ)
  → Tuple (typ A) n → Chain n (pt B)
as-loop-chain e zero t = tt*
as-loop-chain {B = B} e (suc n) (a , t) =
  (pt B , fst (fst e) a) , as-loop-chain e n t

higher : {B : Pointed ℓ} {A : Pointed ℓ'}
  (e : A ≃∙ ((pt B ≡ pt B) , refl)) {n : ℕ}
  (P : Chain n (pt B) → Type ℓP)
  → P (identity-chain n (pt B)) → (v : Tuple (typ A) n)
  → P (as-loop-chain e n v)
higher e P value v = extend-coherence P value (as-loop-chain e _ v)
