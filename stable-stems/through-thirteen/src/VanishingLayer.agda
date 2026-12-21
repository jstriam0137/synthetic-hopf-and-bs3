{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module VanishingLayer where

-- A zero stem has zero group in every section. Consecutive sections
-- across such a stem have the same graded homotopy groups. Below the
-- cutoff the equivalences preserve the comparison from finite spheres.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Isomorphism using (isContr→Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-antisym; ≤-suc; Dichotomyℕ)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; invGroupEquiv; compGroupEquiv)
open import StableStems.Range using (module Stem)
open import SphereSections using (πˢ; sphere≤; above-cutoff; from-base)

G : ℕ → ℕ → Group₀
G s r = πˢ s (sphere≤ r)

abstract
  compare : (s r : ℕ) → s ≤ r → GroupEquiv (Stem.G s 0) (G s r)
  compare s r (k , p) = subst (λ u → GroupEquiv (Stem.G s 0) (G s u)) p (from-base s k)

  vanish : (s : ℕ) → isContr (fst (Stem.G s 0)) → (r : ℕ) → isContr (fst (G s r))
  vanish s c r = Sum.rec (λ p → isOfHLevelRespectEquiv 0 (fst (compare s r p)) c)
    (above-cutoff s r) (Dichotomyℕ s r)

  trivial : {A B : Group₀} → isContr (fst A) → isContr (fst B) → GroupEquiv A B
  trivial c d = isoToEquiv (isContr→Iso c d) , makeIsGroupHom (λ _ _ → isContr→isProp d _ _)

module At (r : ℕ) (zero : isContr (fst (Stem.G (suc r) 0))) where
  private
    high : (s : ℕ) → r < s → isContr (fst (G s (suc r)))
    high s q = Sum.rec (λ p → subst (λ j → isContr (fst (G j (suc r))))
      (≤-antisym q p) (vanish (suc r) zero (suc r))) (above-cutoff s (suc r)) (Dichotomyℕ s (suc r))

  record Change (s : ℕ) : Type₀ where
    field
      equivalence : GroupEquiv (G s r) (G s (suc r))
      preserves : (p : s ≤ r) (x : fst (Stem.G s 0)) →
        fst (fst equivalence) (fst (fst (compare s r p)) x) ≡ fst (fst (compare s (suc r) (≤-suc p))) x

  abstract
    change : (s : ℕ) → Change s
    change s with Dichotomyℕ s r
    ... | Sum.inl p = record
      { equivalence = compGroupEquiv (invGroupEquiv e) f
      ; preserves = λ q → subst (λ t → (x : fst (Stem.G s 0)) →
          fst (fst (compGroupEquiv (invGroupEquiv e) f)) (fst (fst (compare s r t)) x) ≡
          fst (fst (compare s (suc r) (≤-suc t))) x)
          (Cubical.Data.Nat.Order.isProp≤ p q) (λ x → cong (fst (fst f)) (retEq (fst e) x)) }
      where
      e : GroupEquiv (Stem.G s 0) (G s r)
      e = compare s r p
      f : GroupEquiv (Stem.G s 0) (G s (suc r))
      f = compare s (suc r) (≤-suc p)
    ... | Sum.inr q = record
      { equivalence = trivial (above-cutoff s r q) (high s q)
      ; preserves = λ _ _ → isContr→isProp (high s q) _ _ }
