{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.Range where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)

-- A suspension step in the stable range. Its forward map is definitionally
-- the library's suspension on set-truncated pointed sphere maps.
suspension-step : (n m k : ℕ) → (m + suc m) ∸ n ≡ k + 2 →
  GroupEquiv (π'Gr n (S₊∙ (suc m))) (π'Gr (suc n) (S₊∙ (suc (suc m))))
suspension-step n m k range = (fst hom , subst isEquiv agrees (isoToIsEquiv comparison)) , snd hom
  where
  f = suspMap {A = S₊∙ (suc m)} n
  hom = suspMapπ'Hom {A = S₊∙ (suc m)} n
  connected = isConnectedFunSubtr 2 k f
    (subst (λ j → isConnectedFun j f) range (isConnectedSuspMap n m))
  comparison = compIso Tr.setTruncTrunc2Iso
    (compIso (connectedTruncIso 2 f connected) (invIso Tr.setTruncTrunc2Iso))
  agrees : Iso.fun comparison ≡ fst hom
  agrees = funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl)

-- At stage k the sphere dimension is s + 2 + k and the stem is s.
-- π'Gr n indexes pointed maps out of the (n + 1)-sphere.
module Stem (s : ℕ) where
  dimension index : ℕ → ℕ
  dimension k = 2 + (k + s)
  index k = suc (k + (s + s))

  G : ℕ → Group₀
  G k = π'Gr (index k) (S₊∙ (dimension k))

  step : (k : ℕ) → GroupEquiv (G k) (G (suc k))
  step k = suspension-step (index k) m k (cong (_∸ index k) expanded ∙ +∸ (k + 2) (index k))
    where
    m = suc (k + s)
    expanded : m + suc m ≡ (k + 2) + index k
    expanded = solveℕ!

  stabilize : (k : ℕ) → GroupEquiv (G 0) (G k)
  stabilize zero = idGroupEquiv
  stabilize (suc k) = compGroupEquiv {F = G 0} {G = G k} {H = G (suc k)} (stabilize k) (step k)

  Representative : ℕ → Type₀
  Representative k = S₊∙ (suc (index k)) →∙ S₊∙ (dimension k)

  suspend : (f : Representative 0) (k : ℕ) → Representative k
  suspend f zero = f
  suspend f (suc k) = suspMap {A = S₊∙ (dimension k)} (index k) (suspend f k)

  on-representative : (f : Representative 0) (k : ℕ) →
    fst (fst (stabilize k)) ST.∣ f ∣₂ ≡ ST.∣ suspend f k ∣₂
  on-representative f zero = refl
  on-representative f (suc k) = cong (fst (fst (step k))) (on-representative f k)
