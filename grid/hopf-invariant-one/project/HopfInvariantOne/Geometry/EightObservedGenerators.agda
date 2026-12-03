{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EightObservedGenerators where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.Degree17RelationFamily as Family
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.EightRealizationAtCofiber as Base
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr

module At {A B : Pointed₀} (p : A →∙ B) (b : Base.At.Boundary p) (v : Base.At.On.Realization p b) where
  module S = EM.Stage {X = A} {L = Family.coordinates} (v .fst) using (next; projection; layer-evaluation)
  module C = Cof.PointedArrow S.projection using (Cofiber; quotient)
  private
    d = λ (j : Fin 8) → Family.shift (j .fst)
    coordinate : (j : Fin 8) → EM.EMProduct Family.coordinates →∙ EM∙ ℤ/2 (d j)
    coordinate j = (λ x → x j) , refl
  layer-generator : (j : Fin 8) → coHomRed (d j) ℤ/2 C.Cofiber
  layer-generator j = coHomFun∙ (d j) S.layer-evaluation ST.∣ coordinate j ∣₂
  abstract
    generator-restriction : (j : Fin 8) → coHomFun∙ (d j) C.quotient (layer-generator j) ≡ ST.∣ v .fst j ∣₂
    generator-restriction j = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (d j)) refl)
    differential-on-generator : (j : Fin 8) → LES.Sequence.connecting p ℤ/2 (d j) .fst
      (coHomFun∙ (d j) C.quotient (layer-generator j)) ≡ b j
    differential-on-generator j = cong (LES.Sequence.connecting p ℤ/2 (d j) .fst) (generator-restriction j) ∙ v .snd j
