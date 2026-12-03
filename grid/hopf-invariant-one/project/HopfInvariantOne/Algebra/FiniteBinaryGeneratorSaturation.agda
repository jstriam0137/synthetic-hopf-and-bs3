{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteBinaryGeneratorSaturation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
import Cubical.Data.Empty
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Data.Nat using (_^_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.FinSet.Base using (FinSet; card; isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv; invGroupEquiv; idGroupEquiv)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.FiniteEmbeddingSaturation using (saturate)
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates
import HopfInvariantOne.Algebra.FiniteBinaryBasisCardinality as Count

module At (Idx : FinSet ℓ-zero) (H : AbGroup ℓ-zero) (finite : isFinSet (H .fst)) where
  module C = Coordinates.Canonical (Idx .fst) (isFinSet→Discrete (Idx .snd)) Scalars using (module S; Coordinates; forward; equivalence; basis-diagonal; basis-off-diagonal)
  module S = C.S
  private module Size = Count.At.Basis Idx S.Total idGroupEquiv using (finite; cardinality)
  module Given (v : Idx .fst → H .fst) (twice : ∀ x → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd)) where
    private
      module K = AbGroupStr (H .snd)
      pick : H .fst → Bool → H .fst
      pick x false = K.0g
      pick x true = x
      add : ∀ x b c → pick x (b ⊕ c) ≡ pick x b K.+ pick x c
      add x false c = sym (K.+IdL (pick x c))
      add x true false = sym (K.+IdR x)
      add x true true = sym (twice x)
    abstract
      synthesis : AbGroupHom S.Total H
      synthesis = UP.⊕HIT→H-hom (Idx .fst) S.Carrier S.structure H
        (λ i → pick (v i) , makeIsGroupHom (add (v i)))
      on-generator : ∀ i → synthesis .fst (S.basis i .fst true) ≡ v i
      on-generator i = refl
    independent = (a b : S.Total .fst) → synthesis .fst a ≡ synthesis .fst b → a ≡ b
    module From (mono : independent) (bound : card (_ , finite) ≤ 2 ^ card Idx) where
      private
        equiv : AbGroupEquiv S.Total H
        equiv .fst = synthesis .fst , isEmbedding×isSurjection→isEquiv
          (injEmbedding (AbGroupStr.is-set (H .snd)) (λ {a} {b} → mono a b) ,
            saturate (_ , Size.finite) (_ , finite) (synthesis .fst) mono
              (subst (card (_ , finite) ≤_) (sym Size.cardinality) bound))
        equiv .snd = synthesis .snd
      abstract
        chart : AbGroupEquiv H C.Coordinates
        chart = compGroupEquiv (invGroupEquiv equiv) (C.equivalence (Idx .snd))
        reads : ∀ i j → chart .fst .fst (v i) j ≡ C.forward .fst (S.basis i .fst true) j
        reads i j = cong (λ z → chart .fst .fst z j) (sym (on-generator i))
          ∙ cong (λ z → C.forward .fst z j) (retEq (equiv .fst) (S.basis i .fst true))
        selected : ∀ i → chart .fst .fst (v i) i ≡ true
        selected i = reads i i ∙ C.basis-diagonal i true
        missing : ∀ i j → (i ≡ j → Cubical.Data.Empty.⊥) → chart .fst .fst (v i) j ≡ false
        missing i j neq = reads i j ∙ C.basis-off-diagonal i j neq true
