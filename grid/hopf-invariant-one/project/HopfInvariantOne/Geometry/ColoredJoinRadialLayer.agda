{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomGr; coHomFun∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (into; pair)
import HopfInvariantOne.Geometry.ColoredJoinTotalLayers as Layers
import HopfInvariantOne.Geometry.ColoredJoinLayerSummands as S
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Label
import HopfInvariantOne.Geometry.FiniteWedgeCohomology as F
import HopfInvariantOne.Geometry.FiniteCofiberCoordinates as Chart
import HopfInvariantOne.Geometry.ColoredJoinModTwoRadialChart as Coeff
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as R

module At (B : Type₀) (b₀ : B) (m s t : ℕ) where
  module X = Layers.At B b₀ m s using (Parameters; Layer; normalized)
  T = Label.Label m s
  P : T → Type₀
  P = X.Parameters
  e = λ (u : T) → S.Disk.enter (P u) (into (pair s))
  module C = Chart.At T (F.finite-labels m s) e X.Layer X.normalized ℤ/2 (s + t)
    (λ u → coHomGr t ℤ/2 (P u)) (λ u → invGroupEquiv (Coeff.actual (P u) s t))
    using (coordinates; inclusion)
  abstract
    coordinates : AbGroupEquiv (coHomRedGr (s + t) ℤ/2 X.Layer) (ΠAbGroup λ u → coHomGr t ℤ/2 (P u))
    coordinates = C.coordinates
    -- The entire parameter family is read by restriction to its actual
    -- characteristic cofiber, and the scalar is represented on the simplex disk.
    on-cell : (z : coHomRedGr (s + t) ℤ/2 X.Layer .fst) (u : T)
      → Coeff.actual (P u) s t .fst .fst (coordinates .fst .fst z u)
        ≡ coHomFun∙ (s + t) (C.inclusion u) z
    on-cell z u = secEq (Coeff.actual (P u) s t .fst) (coHomFun∙ (s + t) (C.inclusion u) z)
