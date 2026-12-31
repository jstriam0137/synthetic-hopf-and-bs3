{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteTowerSpaces where

-- Spaces used by the finite Adams construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; isContr→Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero)
open import Cubical.Data.Fin.Properties using (Iso-Bool-Fin2; Iso-FinSuc→-Fin→×)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; Bool≃Susp⊥; S¹≃SuspBool)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1; isConnectedEM)
open import FiniteApproximations
import GaneaApproximations as Ganea

private
  variable n : ℕ

  module Suspension (A : Type₀) where
    v : A → Unit
    v _ = tt
    shape : Iso (P.Pushout v v) (Susp A)
    Iso.fun shape (P.inl _) = north
    Iso.fun shape (P.inr _) = south
    Iso.fun shape (P.push x i) = merid x i
    Iso.inv shape north = P.inl tt
    Iso.inv shape south = P.inr tt
    Iso.inv shape (merid x i) = P.push x i
    Iso.sec shape north = refl
    Iso.sec shape south = refl
    Iso.sec shape (merid _ _) = refl
    Iso.ret shape (P.inl tt) = refl
    Iso.ret shape (P.inr tt) = refl
    Iso.ret shape (P.push _ _) = refl

susp : {A : Type₀} → Approx n A → Approx n (Susp A)
susp {A = A} a = via (isoToEquiv (Suspension.shape A))
  (pushout (Suspension.v A) (Suspension.v A) a T.∣ point ∣₁ T.∣ point ∣₁)

sphere : (k : ℕ) → FiniteType (S₊ k)
sphere zero n = via (invEquiv Bool≃Susp⊥) (susp T.∣ void ∣₁)
sphere (suc zero) n = via (invEquiv S¹≃SuspBool) (susp (sphere zero n))
sphere (suc (suc k)) n = susp (sphere (suc k) n)

functions : (s : ℕ) (A : Fin s → Type₀) → ((i : Fin s) → Approx n (A i)) →
  Approx n ((i : Fin s) → A i)
functions zero A p = via (isoToEquiv (isContr→Iso isContrUnit ((λ { () }) , λ f → funExt λ { () })))
  T.∣ point ∣₁
functions (suc s) A p = via (invEquiv (isoToEquiv (Iso-FinSuc→-Fin→× s {A = A})))
  (product (functions s (λ i → A (fsuc i)) (λ i → p (fsuc i))) (p fzero))

module For (V : AbGroup ℓ-zero) (base : FiniteType (fst V)) where
  connected : (k : ℕ) → isConnected 2 (EM V (suc k))
  connected k = isConnectedSubtr' k 2 (isConnectedEM (suc k))

  em : (k : ℕ) → FiniteType (EM V k)
  em zero = base
  em (suc k) n = Ganea.Connected.deloop (0ₖ (suc k))
    (connected k) n
    (via (EM≃ΩEM+1 k) (em k n))

  path : (k : ℕ) (x : EM V (suc k)) → FiniteType (x ≡ 0ₖ (suc k))
  path k x n = via (isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl)))
    (Ganea.Connected.paths (0ₖ (suc k)) (connected k) n
      (via (EM≃ΩEM+1 k) (em k n)) x)

module Binary = For ℤ/2 (λ n → via (isoToEquiv Iso-Bool-Fin2) (sphere 0 n))

module Tower {X : Type₀} (s : ℕ) (d : Fin s → ℕ)
  (f : X → (j : Fin s) → EM ℤ/2 (suc (d j))) where

  next : FiniteType X → FiniteType (fiber f (λ j → 0ₖ (suc (d j))))
  next h n = sum _ (h n) λ x →
    via (isoToEquiv (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)))
      (functions s (λ j → f x j ≡ 0ₖ (suc (d j))) (λ j → Binary.path (d j) (f x j) n))
