{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NativeGradedBarBasisProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm; +-assoc)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Evaluation
import HopfInvariantOne.Geometry.FreeBarOperationAssociativity as Associative
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as Bar
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as W
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Product
import HopfInvariantOne.Geometry.StableOperationProductUnit as Unital
import HopfInvariantOne.Geometry.StableReducedOperationUnit as U

module At (range : G.Cutoffs) (s : ℕ) where
  private module E = Evaluation.At range s using (A; V; Total; tag; apply; unit; basis-positive; positive; cast; coefficient-path)
  Law : (f e : ℕ) → E.A e → E.A f → E.Total → Type₀
  Law f e α β z = E.apply e α (E.apply f β z) ≡ E.apply (f + e) (Product.At.compose f e α β) z
  outer-unit : (f : ℕ) (β : E.A f) (z : E.Total) → Law f 0 U.unit β z
  outer-unit f β z = E.unit (E.apply f β z) ∙ sym (E.coefficient-path (+-zero f) composite z
    ∙ cong (λ v → E.apply f v z) (Unital.At.outer f β))
    where composite = Product.At.compose f 0 U.unit β
  inner-unit : (e : ℕ) (α : E.A e) (z : E.Total) → Law 0 e α U.unit z
  inner-unit e α z = cong (E.apply e α) (E.unit z) ∙ cong (λ v → E.apply e v z) (sym (Unital.At.inner e α))
  private
    both-positive : (g a b : ℕ) (θ : BasisWord (suc a)) (η : BasisWord (suc b)) (z : E.V g) →
      Law (suc b) (suc a) (W.word (suc a) θ) (W.word (suc b) η) (E.tag g z)
    both-positive g a b θ η z =
      cong (E.apply e α) (E.basis-positive g b η z)
      ∙ E.basis-positive (f + g) a θ inner
      ∙ E.cast (+-assoc e f g) outer
      ∙ cong (E.tag ((e + f) + g)) (Associative.At.associative range a b θ η g s z)
      ∙ sym (E.positive g (a + f) fused z)
      ∙ sym (E.coefficient-path (+-comm f e) (Product.At.compose f e α β) (E.tag g z))
      where
      e = suc a
      f = suc b
      α = W.word e θ
      β = W.word f η
      inner = Bar.At.action range b η g s .fst z
      outer = Bar.At.action range a θ (f + g) s .fst inner
      fused = Associative.At.product range a b θ η g s
  abstract
    on-words : (f e : ℕ) (θ : BasisWord e) (η : BasisWord f) (z : E.Total) → Law f e (W.word e θ) (W.word f η) z
    on-words zero e θ η z = subst (λ x → Law zero e (W.word e θ) x z) (sym (cong (W.word 0) (W.unit-word η))) (inner-unit e (W.word e θ) z)
    on-words (suc b) zero θ η z = subst (λ x → Law (suc b) zero x (W.word (suc b) η) z) (sym (cong (W.word 0) (W.unit-word θ))) (outer-unit (suc b) (W.word (suc b) η) z)
    on-words (suc b) (suc a) θ η (g , z) = both-positive g a b θ η z
