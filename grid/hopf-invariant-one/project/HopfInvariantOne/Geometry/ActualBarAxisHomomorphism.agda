{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualBarAxisHomomorphism where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; ⊗DistL+⊗; ⊗AnnihilL)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; trivGroupHom; GroupEquiv→GroupHom; compGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Comparison.TensorEquivalences as T
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.GradedActualBarCup as Axis
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as F

module In (range : G.Cutoffs) where
  module Tensor (s d : ℕ) (B : AbGroup ℓ-zero) where
    private
      module A = F.Bar range s using (two; Y)
      target = A.Y d ⨂ B
    two : Bit.Line.Two target
    two = T.hom-ext (addGroupHom target target idGroupHom idGroupHom) trivGroupHom
      (λ x y → sym (⊗DistL+⊗ x x y) ∙ cong (λ z → _⊗_ {AGr = A.Y d} {BGr = B} z y) (A.two d x) ∙ ⊗AnnihilL y)
  module At (s d : ℕ) (H : AbGroup ℓ-zero) (two : Bit.Line.Two H) where
    module A = Axis.In.At range s d using (I; chart; module S; module B; axis; computes)
    module On (t : A.I → H .fst) where
      private
        module Flat = A.S.Flat using (Carrier; structure; Total)
        v : AbGroupHom Flat.Total H
        v = UP.⊕HIT→H-hom A.I Flat.Carrier Flat.structure H (λ i → Bit.Line.hom H two (t i))
      hom : AbGroupHom A.B.Bar H
      hom = compGroupHom (GroupEquiv→GroupHom A.chart) v
      computes : (i : A.I) → hom .fst (A.axis i) ≡ t i
      computes i = cong (v .fst) (A.computes i)
