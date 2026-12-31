{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StableInduction where

-- An inductive interface to finite generation. A merely chosen
-- group chart is enough to add the next finite presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; pred-≤-pred)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; π'-comm)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import StableStems.Range using (module Stem)
open import FiniteApproximations using (FiniteType)
open import GeneratedFrames using (Generated)
open import FiniteStableGroups using (Inputs; along; stable)

Form : ℕ → Type₁
Form r = FiniteType (fst (Stem.G r 0))

V : ℕ → AbGroup ℓ-zero
V r = Group→AbGroup (Stem.G r 0) (π'-comm (r + r) {A = S₊∙ (2 + r)})

abstract
  add : (r : ℕ) → Inputs r → Form r → Inputs (suc r)
  add r a b s h = extend (pred-≤-pred h)
    where
    extend : suc s ≤ r → Form (suc s)
    extend (zero , p) = subst Form (sym p) b
    extend (suc k , p) = a s (k , +-suc k (suc s) ∙ p)

  chart : (r : ℕ) {G : Group₀} → FiniteType (fst G) → T.∥ GroupEquiv G (Stem.G r 0) ∥₁ → Form r
  chart r h t n = T.rec T.squash₁ (λ e → along (fst e) h n) t

  generate : (r : ℕ) → Inputs r → Generated (V r)
  generate r h = subst Generated (sym (fst (AbGroupPath (V r) (πAb (r + r) (S₊∙ (2 + r))))
    (GroupIso→GroupEquiv (π'Gr≅πGr (suc (r + r)) (S₊∙ (2 + r)))))) (stable r h)
