{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenCofiberReadTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereFirstCofiberOperationChart as Chart
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Named
import HopfInvariantOne.Geometry.Degree17TopCoordinate as Top
import HopfInvariantOne.Geometry.DegreeSixteenCofiberReadType as Cof
import HopfInvariantOne.Geometry.DegreeSixteenOperationReadType as EM
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)

private
  u = Chart.classifying-map
  pull : coHomFun∙ 76 u EM.term ≡ Named.At.square 59 Top.top
  pull = SqRed⁺-natural 60 16 u ST.∣ idfun∙ _ ∣₂ ∙ cong (SqRed⁺ 60 16) (cong ST.∣_∣₂ (∘∙-idʳ u))
from : EM.Reading → Cof.Reading
from (φ , one) = form , sym (cong (form .fst .fst) pull) ∙ Chart.C.reads φ EM.term ∙ one
  where form = Chart.C.pull φ
