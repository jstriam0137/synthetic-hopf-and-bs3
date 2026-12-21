{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthSelector where

-- The two complements of the marked class in π₁₂(S³) form an unordered
-- pair. Either a numbering that hits one of the two, or a numerical
-- invariant that tells them apart, selects an actual complement.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import NineGeometric using (A)
open import NineGeometricKernel using (b)
open import NineDetector using (Choice; two)
import FiniteSelector as F

private
  module X = GroupStr (snd A)

Outside : fst A → Type₀
Outside x = (¬ (x ≡ X.1g)) × (¬ (x ≡ b))

outside-prop : (x : fst A) → isProp (Outside x)
outside-prop x = isProp× (isProp¬ _) (isProp¬ _)

choose : (key : fst A → ℕ)
  → ((x y : Choice) → key (fst x) ≡ key (fst y) → fst x ≡ fst y) → Choice
choose key sep = fst (F.Least.At.choose {X = Choice} (λ x → key (fst x))
  (λ x y p → Σ≡Prop outside-prop (sep x y p)) 1 two)
