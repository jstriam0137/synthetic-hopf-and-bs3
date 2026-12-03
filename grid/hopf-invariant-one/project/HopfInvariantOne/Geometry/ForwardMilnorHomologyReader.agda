{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardMilnorHomologyReader where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Comparison.Homology as H

module At (range : G.Cutoffs) (t s : ℕ) where
  private module B = Cobar.In.Cohomology range t s using (target; homology-equivalence)
  module From (actual dual : H.ShortComplex ℓ-zero)
    (evaluate : AbGroupEquiv (H.Construction.Homology actual) (H.Construction.Homology dual))
    (forward : H.ChainMap dual B.target) where
    private module F = H.Induced {source = dual} {target = B.target} forward using (onHomologyHom)
    abstract
      read : AbGroupHom (H.Construction.Homology actual) (BG.CohomologyPositive t s)
      read = compGroupHom (GroupEquiv→GroupHom evaluate)
        (compGroupHom F.onHomologyHom (GroupEquiv→GroupHom (invGroupEquiv B.homology-equivalence)))
      read-computes : read ≡ compGroupHom (GroupEquiv→GroupHom evaluate)
        (compGroupHom F.onHomologyHom (GroupEquiv→GroupHom (invGroupEquiv B.homology-equivalence)))
      read-computes = refl
