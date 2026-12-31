{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyStableReturn where

-- The inverse to stabilization on S⁹ supplies coherent sections on
-- S¹¹ and S¹². They split off the full twentieth stable stem before
-- selecting any generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import TwentyRimBound using (A)
open import TwentyNinthFourth using (high)
open import TwentyNinthStable using (equivalence)
open import TwentyElevenTransfer using (E₁₁)
open import KappaNuSquare using (X)
import IndexedSuspensions as I
open IsGroupHom

rise = iterate 28 8 2
st₁₁ = iterate 30 10 35
st₁₂ = iterate 31 11 34
back = GroupEquiv→GroupHom (invGroupEquiv equivalence)
s₁₁ = compGroupHom back rise
s₁₂ = compGroupHom s₁₁ E₁₁

abstract
  stable : (v : fst (A 9)) → fst st₁₁ (fst rise v) ≡ fst high v
  stable v = sym (I.Classes.unpack 65 45 _ _ (split 28 8 2 35 v))

  suspends : (x : fst (A 11)) → fst st₁₂ (fst E₁₁ x) ≡ fst st₁₁ x
  suspends x = sym (I.Classes.unpack 65 45 _ _ (split 30 10 1 34 x))

  section₁₁ : (x : fst X) → fst st₁₁ (fst s₁₁ x) ≡ x
  section₁₁ x = stable (fst back x) ∙ secEq (fst equivalence) x

  section₁₂ : (x : fst X) → fst st₁₂ (fst s₁₂ x) ≡ x
  section₁₂ x = suspends (fst s₁₁ x) ∙ section₁₁ x

  recovers : (v : fst (A 9)) → fst s₁₂ (fst st₁₂ (fst (iterate 28 8 3) v))
    ≡ fst (iterate 28 8 3) v
  recovers v = cong (fst s₁₂) (suspends (fst rise v) ∙ stable v)
    ∙ cong (fst (iterate 28 8 3)) (retEq (fst equivalence) v)
