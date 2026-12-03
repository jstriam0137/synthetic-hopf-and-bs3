{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarCartanLeadingAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; inducedHom⨂)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as F
import HopfInvariantOne.Geometry.StableOperationCartanCoproduct as Cartan
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Bar
import HopfInvariantOne.Geometry.NativeWholeCoefficientDifferential as Chain

module In (range : G.Cutoffs) where
  module Pair (p q g h i j : ℕ) where
    private
      module L = Bar.At range p using (Y; V; eval)
      module R = Bar.At range q using (Y; V; eval)
    Target = L.Y (g + i) ⨂ R.Y (h + j)
    module On (z : L.V g) (w : R.V h) where
      act : AbGroupHom (Op.Operations i ⨂ Op.Operations j) Target
      act = inducedHom⨂ (L.eval g i z) (R.eval h j w)
      split : AbGroupHom (Op.Operations (i + j)) Target
      split = compGroupHom (Cartan.At.coproduct i j) act
      pure : (a : Op.Operations i .fst) (b : Op.Operations j .fst) →
        act .fst (a ⊗ b) ≡ (L.eval g i z .fst a ⊗ R.eval h j w .fst b)
      pure a b = refl

  module Boundary (p q g h i j : ℕ) where
    private
      module L = Bar.At range (suc p) using (V; eval)
      module R = Bar.At range (suc q) using (V; eval)
      module Source = Pair (suc p) (suc q) g h i j
      module Left = Pair p (suc q) g h i j
      module Right = Pair (suc p) q g h i j
      dl = F.In.differential range g p
      dr = F.In.differential range h q
    left : AbGroupHom Source.Target Left.Target
    left = inducedHom⨂ (F.In.differential range (g + i) p) idGroupHom
    right : AbGroupHom Source.Target Right.Target
    right = inducedHom⨂ idGroupHom (F.In.differential range (h + j) q)
    module On (z : L.V g) (w : R.V h) where
      private
        module A = Source.On z w using (act; split)
        module B = Left.On (dl .fst z) w using (act; split)
        module C = Right.On z (dr .fst w) using (act; split)
      left-square : (a : Op.Operations (i + j) .fst) →
        left .fst (A.split .fst a) ≡ B.split .fst a
      left-square a = Tensor.hom-ext (compGroupHom A.act left) B.act
        (λ u v → cong (_⊗ R.eval h j w .fst v) (Chain.At.On.commutes range p g i z u))
        (Cartan.At.coproduct i j .fst a)
      right-square : (a : Op.Operations (i + j) .fst) →
        right .fst (A.split .fst a) ≡ C.split .fst a
      right-square a = Tensor.hom-ext (compGroupHom A.act right) C.act
        (λ u v → cong (L.eval g i z .fst u ⊗_) (Chain.At.On.commutes range q h j w v))
        (Cartan.At.coproduct i j .fst a)
