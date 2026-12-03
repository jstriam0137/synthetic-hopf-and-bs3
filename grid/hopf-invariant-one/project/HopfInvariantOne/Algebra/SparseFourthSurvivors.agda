{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseFourthSurvivors where

-- In internal degree 3*2^j+1 (j≥5), the two specified fourth-line
-- primitive words give independent genuine May E₂ classes at weight
-- four. Their original normalized polynomial representatives are
-- actual closed cochains. This does not claim either survives to
-- unfiltered cohomology without the separate bound on primitives.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.SparseFourthWords as Words
import HopfInvariantOne.Algebra.VertexColorings as V
import HopfInvariantOne.Algebra.AtomicColorLift as Lift
import HopfInvariantOne.Algebra.SparseFourthCycles as Cycles
import HopfInvariantOne.Algebra.MaySaturatedCoordinate as Detector
import HopfInvariantOne.Algebra.TwoScalarCoordinates as Two

module Construction (r : ℕ) where
  private
    module W = Words.Construction r
    d = W.d
    k₁ = V.bounded W.vertices₁
    k₂ = V.bounded W.vertices₂
    module D₁ = Detector.Construction d 3 2 W.color₁ k₁
    module D₂ = Detector.Construction d 3 2 W.color₂ k₂
    module E = E₂.InDegree.Page d 3 2
    module C = Cycles.Construction r
  open C public using (firstRawCycle; secondRawCycle; firstCycle; secondCycle)
  firstClass secondClass : E.Homology .fst
  firstClass = E.class firstCycle
  secondClass = E.class secondCycle
  first-coordinate second-coordinate : AbGroupHom E.Homology AC.Scalars
  first-coordinate = D₁.coordinate
  second-coordinate = D₂.coordinate
  first-first : first-coordinate .fst firstClass ≡ true
  first-first = D₁.included W.First.checked firstCycle C.first-representative
    (Lift.Construction.to-counts d 4 4 W.first W.deg₁ refl W.color₁ k₁ W.sat₁)
  first-second : first-coordinate .fst secondClass ≡ false
  first-second = D₁.excluded W.Second.checked secondCycle C.second-representative
    (λ h → W.cross₁ (Lift.Construction.from-counts d 4 4 W.second W.deg₂ refl W.color₁ k₁ h))
  second-first : second-coordinate .fst firstClass ≡ false
  second-first = D₂.excluded W.First.checked firstCycle C.first-representative
    (λ h → W.cross₂ (Lift.Construction.from-counts d 4 4 W.first W.deg₁ refl W.color₂ k₂ h))
  second-second : second-coordinate .fst secondClass ≡ true
  second-second = D₂.included W.Second.checked secondCycle C.second-representative
    (Lift.Construction.to-counts d 4 4 W.second W.deg₂ refl W.color₂ k₂ W.sat₂)

  private
    module Result = Two.Construction E.Homology first-coordinate second-coordinate firstClass secondClass
      first-first first-second second-first second-second
  open Result public using (combination; independent; zero-test; coordinates; recovers)
