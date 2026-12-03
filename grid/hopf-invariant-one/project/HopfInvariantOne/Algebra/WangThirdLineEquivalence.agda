{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdLineEquivalence where

-- The isomorphism sends the scalar one to the named cobar product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true; _⊕_)
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isSurjection; isEmbedding×isSurjection→isEquiv)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.WangCobarTargets as Targets
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops
import HopfInvariantOne.Algebra.WangThirdLine as Line

module Binary (X : AbGroup ℓ-zero) (g : X .fst) where
  private module A = AbGroupStr (X .snd)
  module Spanned (nonzero : g ≡ A.0g → ⊥)
    (spans : (x : X .fst) → PT.∥ (x ≡ A.0g) ⊎ (x ≡ g) ∥₁) where
    private
      order-two : g A.+ g ≡ A.0g
      order-two = PT.rec (A.is-set _ _)
        (λ { (inl h) → h ; (inr h) → Empty.rec (nonzero (GroupTheory.·CancelL (AbGroup→Group X) g (h ∙ sym (A.+IdR g)))) })
        (spans (g A.+ g))
      scalar : Bool → X .fst
      scalar false = A.0g
      scalar true = g
      add : (a b : Bool) → scalar (a ⊕ b) ≡ scalar a A.+ scalar b
      add false b = sym (A.+IdL (scalar b))
      add true false = sym (A.+IdR g)
      add true true = sym order-two
      mono : (a b : Bool) → scalar a ≡ scalar b → a ≡ b
      mono false false h = refl
      mono true true h = refl
      mono false true h = Empty.rec (nonzero (sym h))
      mono true false h = Empty.rec (nonzero h)
      onto : isSurjection scalar
      onto x = PT.map (λ { (inl e) → false , sym e ; (inr e) → true , sym e }) (spans x)

    equivalence : AbGroupEquiv AC.Scalars X
    equivalence .fst = scalar , isEmbedding×isSurjection→isEquiv (injEmbedding A.is-set (λ {x} {y} → mono x y) , onto)
    equivalence .snd = makeIsGroupHom add
    generator : equivalence .fst .fst true ≡ g
    generator = refl
    zero : equivalence .fst .fst false ≡ A.0g
    zero = refl

module At (r : ℕ) where
  private
    module O = Ops.At (suc r)
    module E = Binary.Spanned O.Target O.expected (Targets.At.target-nonzero (suc r)) (Line.At.third-line r)
  open E public using (equivalence; generator; zero)
