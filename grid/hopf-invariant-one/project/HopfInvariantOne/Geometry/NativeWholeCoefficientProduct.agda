{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NativeWholeCoefficientProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Evaluation
import HopfInvariantOne.Geometry.NativeGradedBarBasisProduct as Basis
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Product
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Words
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)

module At (range : G.Cutoffs) (s g f e : ℕ) (z : Evaluation.At.V range s g) where
  private
    module E = Evaluation.At range s using (apply; eval; module In; Y; cast; extract; A; tag)
    module B = Basis.At range s using (Law; on-words)
    A = Product.Operations
    p : (g + f) + e ≡ g + (f + e)
    p = sym (+-assoc g f e)
    target = E.Y (g + (f + e))
    coefficient = Product.At.product f e
    result = E.eval g (f + e) z
    move = Grade.At.hom E.Y p
    WithOuter : (α : E.A e) → AbGroupHom (A f) target
    WithOuter α = compGroupHom (E.eval g f z) (compGroupHom (E.In.action (g + f) e α) move)
    MultiplyOuter : (α : E.A e) → AbGroupHom (A f) target
    MultiplyOuter α = compGroupHom ((λ β → α ⊗ β) , makeIsGroupHom (⊗DistR+⊗ α)) (compGroupHom coefficient result)
    WithInner : (β : E.A f) → AbGroupHom (A e) target
    WithInner β = compGroupHom (E.eval (g + f) e (E.eval g f z .fst β)) move
    MultiplyInner : (β : E.A f) → AbGroupHom (A e) target
    MultiplyInner β = compGroupHom ((λ α → α ⊗ β) , makeIsGroupHom (λ a b → ⊗DistL+⊗ a b β)) (compGroupHom coefficient result)
    axis : (θ : BasisWord e) (η : BasisWord f) → WithInner (Words.word f η) .fst (Words.word e θ) ≡ MultiplyInner (Words.word f η) .fst (Words.word e θ)
    axis θ η = E.extract (sym (E.cast p _) ∙ B.on-words f e θ η (E.tag g z))
    fixed : (θ : BasisWord e) (β : E.A f) → WithOuter (Words.word e θ) .fst β ≡ MultiplyOuter (Words.word e θ) .fst β
    fixed θ = Words.At.complete f target (WithOuter (Words.word e θ)) (MultiplyOuter (Words.word e θ)) (axis θ)
  abstract
    associative : (β : E.A f) (α : E.A e) → WithInner β .fst α ≡ MultiplyInner β .fst α
    associative β = Words.At.complete e target (WithInner β) (MultiplyInner β) (λ θ → fixed θ β)
    composite : (β : E.A f) (α : E.A e) → B.Law f e α β (E.tag g z)
    composite β α = E.cast p _ ∙ cong (E.tag (g + (f + e))) (associative β α)
