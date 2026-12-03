{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates where

-- Actual finite EM products and actual relative layer groups evaluate
-- isomorphically on coordinates of the matching absolute degree.
-- This is the geometric E₁ coordinate calculation, before any claim
-- identifying its differential or its E₂ with a Steenrod resolution.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Instances.Pi using (ΠGroupIso)
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
open import HopfInvariantOne.Geometry.FiniteEMTower
import HopfInvariantOne.Geometry.FiniteProductHomotopy as Product
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
open import HopfInvariantOne.Geometry.EMHomotopySupport

module Coordinates (L : EMCoordinates) where
  module G = Support ℤ/2
  module E (n : ℕ) = Eval.Evaluation ℤ/2 n
  module K = Eval.Coefficients ℤ/2

  family : Fin (EMCoordinates.count L) → Pointed₀
  family j = EM∙ ℤ/2 (EMCoordinates.degree L j)

  matching-coefficients : (n : ℕ) → AbGroup ℓ-zero
  matching-coefficients n = ΠAbGroup (λ j → G.coefficient-group n (EMCoordinates.degree L j))

  product-equivalence : (n : ℕ)
    → AbGroupEquiv (πAb n (EMProduct L)) (matching-coefficients n)
  product-equivalence n = compGroupEquiv (Product.Homotopy.equivalence family n)
    (GroupIso→GroupEquiv (ΠGroupIso λ j → GroupEquiv→GroupIso
      (G.EM-supported-equivalence n (EMCoordinates.degree L j))))

  coordinate-map : (j : Fin (EMCoordinates.count L)) → EMProduct L →∙ family j
  coordinate-map j = Product.projection family j

  coordinate-class : (n : ℕ) (j : Fin (EMCoordinates.count L))
    → EMCoordinates.degree L j ≡ 2 + n → coHomRed (2 + n) ℤ/2 (EMProduct L)
  coordinate-class n j degree = ST.∣ G.degree-map degree ∘∙ coordinate-map j ∣₂

  coordinate-computation : (n : ℕ) (x : πAb n (EMProduct L) .fst)
    (j : Fin (EMCoordinates.count L)) (degree : EMCoordinates.degree L j ≡ 2 + n)
    → product-equivalence n .fst .fst x j degree
      ≡ G.coordinate n (EMCoordinates.degree L j) degree .fst
        (πAbMap n (coordinate-map j) .fst x)
  coordinate-computation n x j degree = refl

  evaluation-is-coordinate : (n : ℕ) (x : πAb n (EMProduct L) .fst)
    (j : Fin (EMCoordinates.count L)) (degree : EMCoordinates.degree L j ≡ 2 + n)
    → E.evaluate n (coordinate-class n j degree) .fst x
      ≡ product-equivalence n .fst .fst x j degree
  evaluation-is-coordinate n x j degree = cong (K.coefficient-hom n .fst)
    (πAbMap-compose-point n (G.degree-map degree) (coordinate-map j) x)

module RelativeCoordinates {X : Pointed₀} {L : EMCoordinates}
  (observations : Observations X L) where
  module S = Stage observations
  module P = Coordinates L

  -- The source is π_(n+2)(fiber of the stage inclusion), hence the
  -- relative group π_(n+3)(X,next).  The matching coordinate degree on
  -- the right is therefore n+3, with no hidden index normalization.
  relative-equivalence : (n : ℕ)
    → AbGroupEquiv (πAb n (fiber∙ S.projection)) (P.matching-coefficients (suc n))
  relative-equivalence n = compGroupEquiv (S.layer-homotopy-equivalence n) (P.product-equivalence (suc n))

  relative-coordinate-computation : (n : ℕ) (x : πAb n (fiber∙ S.projection) .fst)
    (j : Fin (EMCoordinates.count L)) (degree : EMCoordinates.degree L j ≡ 3 + n)
    → relative-equivalence n .fst .fst x j degree
      ≡ P.product-equivalence (suc n) .fst .fst (S.layer-homotopy-equivalence n .fst .fst x) j degree
  relative-coordinate-computation n x j degree = refl

  relative-evaluation-is-coordinate : (n : ℕ) (x : πAb n (fiber∙ S.projection) .fst)
    (j : Fin (EMCoordinates.count L)) (degree : EMCoordinates.degree L j ≡ 3 + n)
    → P.E.evaluate (suc n) (P.coordinate-class (suc n) j degree) .fst
        (S.layer-homotopy-equivalence n .fst .fst x)
      ≡ relative-equivalence n .fst .fst x j degree
  relative-evaluation-is-coordinate n x j degree = P.evaluation-is-coordinate (suc n)
    (S.layer-homotopy-equivalence n .fst .fst x) j degree
