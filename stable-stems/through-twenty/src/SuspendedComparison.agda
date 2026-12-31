{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedComparison where

-- A mod-p comparison of spaces stays a comparison after suspension.
-- Use the two poles and the family of meridians, allowing arbitrary
-- maps of spaces instead of prescribing a path at the basepoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.HITs.Susp using (Susp; suspFun; funSpaceSuspIso; north; south; merid)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1; isConnectedEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import PrimeCofibreTransfer using (Comparison)
open import FibreCohomology using (pull)
open import LoopDetection using (Killed)

module At {X Y : Type₀} (x : X) (f : X → Y) (p : ℕ) (c : Comparison p f) where
  private
    module On (A : AbGroup ℓ-zero) (h : Killed p (AbGroup→Group A)) where
      abstract
        edge : (n : ℕ) (a b : EM A n) → isEquiv (pull f (a ≡ b))
        edge zero a b = propBiimpl→isEquiv (isPropΠ λ _ → hLevelEM A zero _ _)
          (isPropΠ λ _ → hLevelEM A zero _ _) (λ v _ → v x)
        edge (suc n) a b = T.rec (isPropIsEquiv _) (λ r → T.rec (isPropIsEquiv _) (λ s →
          subst (λ u → isEquiv (pull f u))
            (ua (EM≃ΩEM+1 {G = A} n) ∙ (λ i → r i ≡ s i)) (c A h n))
          (fst (paths b))) (fst (paths a))
          where
          paths : (z : EM A (suc n)) → isConnected 1 (0ₖ (suc n) ≡ z)
          paths z = isConnectedPath 1 (isConnectedSubtr' n 2 (isConnectedEM {G' = A} (suc n))) _ _

      module Degree (n : ℕ) where
        Z = EM A n
        change : (Susp Y → Z) ≃ (Susp X → Z)
        change = compEquiv (isoToEquiv (invIso funSpaceSuspIso)) (compEquiv
          (Σ-cong-equiv-snd λ a → Σ-cong-equiv-snd λ b → _ , edge n a b)
          (isoToEquiv funSpaceSuspIso))

        abstract
          compare : isEquiv (pull (suspFun f) Z)
          compare = subst {x = fst change} isEquiv (funExt λ u → funExt λ { north → refl ; south → refl
            ; (merid y i) → refl }) (snd change)

  once : Comparison p (suspFun f)
  once = On.Degree.compare

S² : {X Y : Type₀} → (X → Y) → Susp (Susp X) → Susp (Susp Y)
S² f = suspFun (suspFun f)

abstract
  twice : {X Y : Type₀} (x : X) (f : X → Y) (p : ℕ) → Comparison p f → Comparison p (S² f)
  twice x f p c = At.once north (suspFun f) p (At.once x f p c)
