{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorBigraded where

-- Exact internal degrees in the actual normalized Milnor complex and
-- its genuine kernel/image cohomology. No Steenrod Ext identification
-- is assumed or asserted by this construction.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as Normalized
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Comparison.Homology as HC

discard : (degree n : ℕ) → AbGroupHom (Normalized.N n) (Full.A n)
discard degree n = compGroupHom (Normalized.include n) (Internal.At.G.Level.discard n degree)

N : ℕ → ℕ → AbGroup ℓ-zero
N degree n = Group→AbGroup (kerGroup (discard degree n))
  (λ x y → kerGroup≡ (discard degree n) (AbGroupStr.+Comm (Normalized.N n .snd) (x .fst) (y .fst)))

include : (degree n : ℕ) → AbGroupHom (N degree n) (Normalized.N n)
include degree n = fst , makeIsGroupHom (λ _ _ → refl)

asHomogeneous : (degree n : ℕ) → AbGroupHom (N degree n) (Internal.Homogeneous degree n)
asHomogeneous degree n .fst x = x .fst .fst , x .snd
asHomogeneous degree n .snd = makeIsGroupHom λ x y → kerGroup≡ (Internal.At.G.Level.discard n degree) refl

d : (degree n : ℕ) → AbGroupHom (N degree n) (N degree (suc n))
d degree n .fst x = Normalized.d n .fst (x .fst) ,
  (cong (Internal.At.G.Level.discard (suc n) degree .fst)
    (sym (Internal.d-underlying degree n (asHomogeneous degree n .fst x)))
   ∙ Internal.d degree n .fst (asHomogeneous degree n .fst x) .snd)
d degree n .snd = makeIsGroupHom λ x y → kerGroup≡ (discard degree (suc n))
  (IsGroupHom.pres· (Normalized.d n .snd) (x .fst) (y .fst))

d-squared : (degree n : ℕ) (x : N degree n .fst)
  → d degree (suc n) .fst (d degree n .fst x) ≡ AbGroupStr.0g (N degree (suc (suc n)) .snd)
d-squared degree n x = kerGroup≡ (discard degree (suc (suc n))) (Normalized.d-squared n (x .fst))

d-underlying : (degree n : ℕ) (x : N degree n .fst)
  → include degree (suc n) .fst (d degree n .fst x) ≡ Normalized.d n .fst (include degree n .fst x)
d-underlying degree n x = refl

complex : (degree n : ℕ) → HC.ShortComplex ℓ-zero
complex degree n .HC.ShortComplex.Incoming = N degree n
complex degree n .HC.ShortComplex.Middle = N degree (suc n)
complex degree n .HC.ShortComplex.Outgoing = N degree (suc (suc n))
complex degree n .HC.ShortComplex.incoming = d degree n
complex degree n .HC.ShortComplex.outgoing = d degree (suc n)
complex degree n .HC.ShortComplex.square-zero = d-squared degree n

module Cohomology (degree n : ℕ) = HC.Construction (complex degree n)

-- The second argument n denotes cohomological degree n+1.
CohomologyPositive : ℕ → ℕ → AbGroup ℓ-zero
CohomologyPositive degree n = Cohomology.Homology degree n
