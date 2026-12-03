{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NormalizedBarFrontLetter where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; inducedHom⨂)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; trivGroupHom; idGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarCoefficientPrefixLinearity as Prefix
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Act
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.StableOperationCartanCoproduct as Cartan

module In (range : G.Cutoffs) where
  private module B = Bar.In range using (B; free-leading; unit-leading)
  module Step (p q g h : ℕ) (x : B.B g p .fst) (z : B.free-leading h q .fst) where
    -- Keep a positive first coproduct term as a new normalized front letter.
    -- Its zero-degree part is degenerate. The other term multiplies the
    -- leading coefficient of the remaining right bar word.
    reduced-prefix : (i : ℕ) → AbGroupHom (Op.Operations i) (B.B (i + g) (suc p))
    reduced-prefix zero = trivGroupHom
    reduced-prefix (suc a) = compGroupHom (Prefix.At.coefficients range a g p) (evaluation x)
      where
      evaluation : (v : B.B g p .fst) → AbGroupHom (HomAbGroup (B.B g p) (B.B (suc a + g) (suc p))) (B.B (suc a + g) (suc p))
      evaluation v = (λ f → f .fst v) , makeIsGroupHom (λ _ _ → refl)
    module InDegree (i j : ℕ) where
      Output = B.B (i + g) (suc p) ⨂ B.free-leading (h + j) q
      letter : AbGroupHom (Op.Operations i ⨂ Op.Operations j) Output
      letter = inducedHom⨂ (reduced-prefix i) (Act.At.eval range q h j z)
      cut : AbGroupHom (Op.Operations (i + j)) Output
      cut = compGroupHom (Cartan.At.coproduct i j) letter
      pure : (a : Op.Operations i .fst) (b : Op.Operations j .fst) →
        letter .fst (a ⊗ b) ≡ (reduced-prefix i .fst a ⊗ Act.At.eval range q h j z .fst b)
      pure _ _ = refl
      with-unit-leading : AbGroupHom (Op.Operations (i + j)) (B.free-leading (i + g) (suc p) ⨂ B.free-leading (h + j) q)
      with-unit-leading = compGroupHom cut (inducedHom⨂ (B.unit-leading (i + g) (suc p)) idGroupHom)
