{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedLoopHomotopyShift where

-- Flatten actual iterated loop-space homotopy groups with their proved
-- group laws.  πAb n has absolute degree n+2 throughout.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (GrIso-πΩ-π)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

private variable ℓ : Level

one : (n : ℕ) (A : Pointed ℓ)
  → AbGroupEquiv (πAb n (Ω A)) (πAb (suc n) A)
one n A = GroupIso→GroupEquiv (GrIso-πΩ-π (suc n))

iterated : (m n : ℕ) (A : Pointed ℓ)
  → AbGroupEquiv (πAb n ((Ω^ m) A)) (πAb (m + n) A)
iterated zero n A = idGroupEquiv
iterated (suc m) n A = subst
  (λ k → AbGroupEquiv (πAb n ((Ω^ (suc m)) A)) (πAb k A))
  (+-suc m n)
  (compGroupEquiv (one n ((Ω^ m) A)) (iterated m (suc n) A))
