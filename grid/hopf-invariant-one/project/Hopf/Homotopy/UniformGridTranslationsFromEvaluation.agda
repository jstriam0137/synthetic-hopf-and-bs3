{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Homotopy.UniformGridTranslationsFromEvaluation where

-- Actual finite-grid multiplication and actual chart observations,
-- assembled up to the two whole unit-section equalities. The final
-- finite factory supplies those equalities using carrier refinement;
-- this consumer alone is not a closed finite Hopf endpoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left; right)
open import Hopf.Homotopy.SphereProbes using (Probe; ProbeLoops; probeUniformLoops)
import Hopf.Carriers.FiniteGridCarrier as Input
import Hopf.Cochains.UniformGridMultiplication as Multiplication
import Hopf.Cochains.MixedFinitePairObservations as Observations
import Hopf.Geometry.GridUnitAxisChart9 as AxisCharts
import Hopf.Geometry.GridUnitAxisIdentity9 as Identities
import Hopf.Cochains.PairGridSwapCochains9 as Swaps
import Hopf.Homotopy.SphereTranslationFromSectionTest as Test

module Construction (a : AlgebraCase) (algebra : Input.At.Data a) where
  module M = Multiplication.Construction a algebra
    using (multiply; product; carriedSection; carriedReadback; identitySection)
  module G = Observations.Geometry a
  module Swap = Swaps.Construction a using (axisEquiv; preservesUniversal)
  module Identity = Identities.Construction a left using (identityUniversal)

  e : Sphere a
  e = Observations.unitPole a
  Left Right : Sphere a → Sphere a
  Left = M.multiply e
  Right x = M.multiply x e

  unitSection : (side : UnitSide) → G.AxisSection side (Sphere a)
  unitSection side = G.C.lower10 (G.C.lower11 (G.C.lower12 (G.C.lower13
    (G.C.lower14 (G.C.lower15
      (G.C.res15 (G.G.axis-in-product-boundary side) M.carriedSection))))))

  leftExpected : G.AxisSection left (Sphere a)
  leftExpected = M.identitySection
  rightExpected : G.AxisSection right (Sphere a)
  rightExpected = equivFun (Swap.axisEquiv (Sphere a)) M.identitySection

  Y = Probe (sphere-dimension a)
  module LeftChart = AxisCharts.Construction.Target a left Y using (sphereChart)
  module RightChart = AxisCharts.Construction.Target a right Y using (sphereChart)

  leftObservation : (h : Sphere a → Y) →
    G.P.post9 (G.G.AxisBoundary left) h (unitSection left)
    ≡ equivFun LeftChart.sphereChart (h ∘ Left)
  leftObservation h =
    cong (G.observe15 left h) (sym M.carriedReadback)
    ∙ Observations.leftObservation a (Sphere a) Y (ProbeLoops (sphere-dimension a))
        (probeUniformLoops (sphere-dimension a)) h M.product

  rightObservation : (h : Sphere a → Y) →
    G.P.post9 (G.G.AxisBoundary right) h (unitSection right)
    ≡ equivFun RightChart.sphereChart (h ∘ Right)
  rightObservation h =
    cong (G.observe15 right h) (sym M.carriedReadback)
    ∙ Observations.rightObservation a (Sphere a) Y (ProbeLoops (sphere-dimension a))
        (probeUniformLoops (sphere-dimension a)) h M.product

  leftUniversal : isEquiv (λ (h : Sphere a → Y) →
    G.P.post9 (G.G.AxisBoundary left) h leftExpected)
  leftUniversal = Identity.identityUniversal

  rightUniversal : isEquiv (λ (h : Sphere a → Y) →
    G.P.post9 (G.G.AxisBoundary right) h rightExpected)
  rightUniversal = Swap.preservesUniversal (G.G.AxisBoundary left)
    (Sphere a) Y M.identitySection Identity.identityUniversal

  module WithReadbacks
    (leftReadback : unitSection left ≡ leftExpected)
    (rightReadback : unitSection right ≡ rightExpected) where

    leftReadbackObservation : (h : Sphere a → Y) →
      G.P.post9 (G.G.AxisBoundary left) h leftExpected
      ≡ equivFun LeftChart.sphereChart (h ∘ Left)
    leftReadbackObservation h =
      sym (cong (G.P.post9 (G.G.AxisBoundary left) h) leftReadback)
      ∙ leftObservation h

    rightReadbackObservation : (h : Sphere a → Y) →
      G.P.post9 (G.G.AxisBoundary right) h rightExpected
      ≡ equivFun RightChart.sphereChart (h ∘ Right)
    rightReadbackObservation h =
      sym (cong (G.P.post9 (G.G.AxisBoundary right) h) rightReadback)
      ∙ rightObservation h

    module L = Test.Construction (sphere-dimension a) (G.AxisSection left Y)
      LeftChart.sphereChart Left
      (λ h → G.P.post9 (G.G.AxisBoundary left) h leftExpected)
      leftUniversal leftReadbackObservation using (translationEquivalence)
    module R = Test.Construction (sphere-dimension a) (G.AxisSection right Y)
      RightChart.sphereChart Right
      (λ h → G.P.post9 (G.G.AxisBoundary right) h rightExpected)
      rightUniversal rightReadbackObservation using (translationEquivalence)

    leftTranslation : isEquiv Left
    leftTranslation = L.translationEquivalence
    rightTranslation : isEquiv Right
    rightTranslation = R.translationEquivalence
