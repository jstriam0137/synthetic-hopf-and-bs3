{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.InitialSphereParityKernel where

-- Identify the bottom group of the actual first Adams fiber, including
-- its map to the sphere: the inclusion of the integers of parity zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Group.Base using (πIso; π'Gr≅πGr; π'∘∙Hom; Ω^→≈post∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
import HopfInvariantOne.Geometry.InitialSphereKernel as First
import HopfInvariantOne.Geometry.KernelConjugacy as Conjugacy
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Coeff

module Sphere (k : ℕ) where
  module F = First.Construction k
  module P = Parity.Sphere k
  module I = P.I
  X = P.X
  Y = F.P
  E = P.E
  private
    to-sphere-model = invGroupIso (π'Gr≅πGr (suc k) X)
    to-em-model = invGroupIso (π'Gr≅πGr (suc k) E)
    model-natural : (x : πAb k X .fst)
      → P.observation .fst (Iso.fun (to-sphere-model .fst) x)
       ≡ Iso.fun (to-em-model .fst) (πAbMap k I.fundamental .fst x)
    model-natural = ST.elim (λ _ → ST.isSetPathImplicit) (λ u →
      cong ST.∣_∣₂ (funExt⁻ (cong fst (Ω^→≈post∘∙ (suc k) I.fundamental)) u))
    single = πIso F.singleton (suc k)
    em-coeff = Coeff.Coefficients.EM-homotopy-equivalence ℤ/2 k
    coordinate-map : I.coordinate ∘∙ I.S.q ≡ I.fundamental
    coordinate-map = →∙Homogeneous≡ (isHomogeneousEM P.N) refl

  degree = compGroupEquiv (GroupIso→GroupEquiv to-sphere-model) P.degree
  layer-coeff = compGroupEquiv single em-coeff

  square : (x : πAb k X .fst) → layer-coeff .fst .fst (πAbMap k I.S.q .fst x) ≡ Parity.parity .fst (degree .fst .fst x)
  square x = cong (em-coeff .fst .fst)
    (sym (πAbMap-compose-point k I.coordinate I.S.q x) ∙ cong (λ h → πAbMap k h .fst x) coordinate-map
      ∙ sym (Iso.sec (π'Gr≅πGr (suc k) E .fst) (πAbMap k I.fundamental .fst x)))
    ∙ cong (P.coefficient .fst .fst) (sym (model-natural x))
    ∙ P.formula (Iso.fun (to-sphere-model .fst) x)

  module Comparison = Conjugacy.Square (πAbMap k I.S.q) Parity.parity degree layer-coeff square

  bottom = compGroupEquiv F.bottom-kernel Comparison.equivalence

  inclusion : (x : πAb k I.S.next .fst) → bottom .fst .fst x .fst ≡ degree .fst .fst (πAbMap k I.S.projection .fst x)
  inclusion x = cong (degree .fst .fst) (F.bottom-inclusion x)
