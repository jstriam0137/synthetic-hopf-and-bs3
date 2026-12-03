{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EightRealizationAtCofiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17RelationFamily as Family
import HopfInvariantOne.Geometry.FiniteEMGeneratorRealization as Gen
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.FiniteEMTower as EM

module At {A B : Pointed₀} (p : A →∙ B) where
  private module C = Cof.PointedArrow p using (Cofiber; quotient)
  Boundary = (j : Fin 8) → coHomRed (suc (Family.shift (j .fst))) ℤ/2 C.Cofiber
  module On (b : Boundary) where
    Restricts = (j : Fin 8) → coHomFun∙ (suc (Family.shift (j .fst))) C.quotient (b j) ≡ 0ₕ∙ (suc (Family.shift (j .fst)))
    Realization = Σ[ v ∈ EM.Observations A Family.coordinates ] ((j : Fin 8) →
      LES.Sequence.connecting p ℤ/2 (Family.shift (j .fst)) .fst ST.∣ v j ∣₂ ≡ b j)
    abstract
      realize : Restricts → PT.∥ Realization ∥₁
      realize null = Gen.GeneratorStep.merely-realize p Family.coordinates b null
