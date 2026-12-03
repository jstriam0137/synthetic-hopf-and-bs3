{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardMilnorMiddleAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.ForwardMilnorHomologyReader as Read
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.MiddleFormMapAgreement as Middle

module At (range : G.Cutoffs) (t s : ℕ) (actual dual : H.ShortComplex ℓ-zero)
  (chart : AbGroupEquiv (H.Construction.Homology actual) (H.Construction.Homology dual)) where
  private module B = Cobar.In.Cohomology range t s using (target; homology-equivalence)
  module From (f g : H.ChainMap dual B.target) where
    private module R (h : H.ChainMap dual B.target) = Read.At.From range t s actual dual chart h using (read; read-computes)
    abstract
      agrees : H.ChainMap.onMiddle f ≡ H.ChainMap.onMiddle g → R.read f ≡ R.read g
      agrees eq = R.read-computes f ∙ cong
        (λ u → compGroupHom (GroupEquiv→GroupHom chart) (compGroupHom u (GroupEquiv→GroupHom (invGroupEquiv B.homology-equivalence))))
        (Middle.At.agree f g (λ z → cong (λ v → v .fst (z .fst)) eq)) ∙ sym (R.read-computes g)
