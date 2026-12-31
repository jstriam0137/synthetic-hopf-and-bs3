{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module InvolutionKernel where

-- An arbitrary integral multiple of an involution has one of two
-- values. When the involution is nonzero, the alternative is a
-- proposition and therefore survives propositional truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum as Sum using (_⊎_; isProp⊎)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.TwoValues using (module Pair)

module At (A : Group₀) (w : fst A) (two : pos 2 ℤ[ A ]· w ≡ GroupStr.1g (snd A)) where
  module X = GroupStr (snd A)
  module I = Pair A w two
  private module V = GroupTheory A
  abstract
    multiple : (z : ℤ) → I.Either (z ℤ[ A ]· w)
    multiple (pos n) = I.times n
    multiple (negsuc n) = Sum.map
      (λ q → ℤ·-negsuc A n w ∙ cong X.inv q ∙ V.inv1g)
      (λ q → ℤ·-negsuc A n w ∙ cong X.inv q
        ∙ sym (V.invUniqueR {g = w} {h = w} I.square)) (I.times (suc n))

    cases : ¬ (w ≡ X.1g) → (x : fst A) → T.∥ Σ[ z ∈ ℤ ] z ℤ[ A ]· w ≡ x ∥₁ →
      (x ≡ X.1g) ⊎ (x ≡ w)
    cases live x = T.rec (isProp⊎ (X.is-set _ _) (X.is-set _ _) (λ a b → live (sym b ∙ a)))
      (λ { (z , e) → subst I.Either e (multiple z) })
