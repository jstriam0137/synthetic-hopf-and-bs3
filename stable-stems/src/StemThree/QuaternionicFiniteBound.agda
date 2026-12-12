{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.QuaternionicFiniteBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import StemThree.FiniteFamilyBound
open import StemThree.BoundTransfers using (group-equiv-bound)
open import StemThree.JamesFiniteBound using (six-three-bound)
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant-signed)
open import StableHopfMultiple using (Signed)
import HopfInvariantSection as Section
import QuaternionicGeneration as Reduction
import QuaternionicBoundaryStable as Calibration
import StemThree.StableFiniteBound as Finite

module Construction (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
  (left : isEquiv (raw e)) (right : isEquiv (λ x → raw x e)) where
  module Actual = Reduction.Construction e raw left right
  module Q = Actual.Q
  module W = Actual.W
  module Cal = Calibration.Construction e raw left right
  F : Pointed₀
  F = Q.LES.fib
  G : Group₀
  G = π'Gr 5 F
  H : GroupHom W.G ℤGroup
  H = GroupHom-HopfInvariant-π' 2

  abstract
    fibre-bound : Bound 12 (fst G)
    fibre-bound = PT.rec (isPropBound 12 (fst G))
      (λ chart → group-equiv-bound {G = π'Gr 5 (S₊∙ 3)} {H = G}
        (invGroupEquiv chart) six-three-bound)
      (Q.fibre-groups-merely-spherical 5)

  module S = Section.Split {A = W.G} {D = G} Q.degree-to-hopf Q.connecting7 H
    Q.integer-exact-at-pi7S4 Q.connecting7-surjective
    (subst (λ a → Signed 1 (fst H a)) (sym Q.degree-one-is-hopf) Cal.projection-unit)

  into-stem : GroupHom G W.GΣ
  into-stem = compGroupHom S.section W.E

  zero-lift : (a : fst W.G) → fst H a ≡ pos 0 →
    PT.∥ Σ[ d ∈ fst G ] fst into-stem d ≡ fst W.E a ∥₁
  zero-lift a p = PT.∣ fst Q.connecting7 a , cong (fst W.E) (S.section-unique a p) ∣₁

  abstract
    suspension-image-bound : ImageBound 24 (fst W.E)
    suspension-image-bound = Finite.bound-image {A = W.G} {D = G} {P = W.GΣ}
      W.E H into-stem zero-lift
      W.square whitehead-invariant-signed W.square-suspends-to-zero fibre-bound

    stem-bound : Bound 24 (fst W.GΣ)
    stem-bound = image-surjection (fst W.E) W.suspension-onto suspension-image-bound
