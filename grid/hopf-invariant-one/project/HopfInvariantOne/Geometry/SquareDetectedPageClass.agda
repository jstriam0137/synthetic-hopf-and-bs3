{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SquareDetectedPageClass where

-- All constructions refer to the same representative of the same lift.
-- Every continuation of the first two fibers has a nonzero cycle modulo
-- actual incoming boundaries. The same is true for another second-stage
-- projection v if v kills cohomology in the single detected degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection)
import HopfInvariantOne.Geometry.SphereFirstPageClass as Page
import HopfInvariantOne.Geometry.FirstFiberSquareObstruction as Detection

module At (k n j : ℕ) (above : 2 + k ≤ 5 + n) (bound : suc j ≤ 2 + k)
  (f : S₊∙ (5 + n) →∙ S₊∙ (2 + k)) where
  module O = Detection.At k (3 + n) j above bound f
  module P = Page.Sphere k n above f
  F : Pointed₀
  F = P.Y
  d = O.D.d

  module Chosen (data₁ : O.Result) where
    w : P.LiftData
    w = data₁ .fst
    c : O.Coordinate
    c = data₁ .snd .fst
    Z = fiber∙ c

    module AfterCoordinate {V W U : Pointed₀} (p₃ : V →∙ Z) (p₄ : W →∙ V) (p₅ : U →∙ W) where
      module T = P.Tower (projection c) p₃ p₄ p₅
      module L = T.Lifted w
      nonzero : ¬ (L.class ≡ T.E.S.Hg.0g)
      nonzero = L.nonzero (data₁ .snd .snd .snd)
      open L public using (class; survives-d₂)

    module AfterResolutionStep {B V W U : Pointed₀} (v : B →∙ F) (p₃ : V →∙ B) (p₄ : W →∙ V) (p₅ : U →∙ W)
      (restriction-zero : (x : coHom d ℤ/2 (typ F)) → coHomFun d (v .fst) x ≡ 0ₕ d) where
      module T = P.Tower v p₃ p₄ p₅
      module L = T.Lifted w
      nonzero : ¬ (L.class ≡ T.E.S.Hg.0g)
      nonzero = L.nonzero (O.no-second-lift v restriction-zero PT.∣ data₁ ∣₁)
      open L public using (class; survives-d₂)

  -- A closed, merely existing class-and-coordinate package. The module
  -- above upgrades each member without any additional assumption in
  -- the actual fiber of the constructed coordinate.
  choose : Witness (cofib∙ (f .fst)) (2 + k) (suc j) bound → PT.∥ O.Result ∥₁
  choose = O.detects

  module Uniform {B V W U : Pointed₀} (v : B →∙ F) (p₃ : V →∙ B) (p₄ : W →∙ V) (p₅ : U →∙ W)
    (restriction-zero : (x : coHom d ℤ/2 (typ F)) → coHomFun d (v .fst) x ≡ 0ₕ d) where
    module T = P.Tower v p₃ p₄ p₅
    NonzeroCycle = Σ[ e ∈ T.E.S.Homology .fst ] ((¬ (e ≡ T.E.S.Hg.0g)) × (T.E.W.geometric-d₂ .fst e ≡ T.E.T.Hg.0g))
    from-data : O.Result → NonzeroCycle
    from-data data₁ = L.class , L.nonzero excludes , L.survives-d₂
      where
      module L = T.Lifted (data₁ .fst)
      excludes : ¬ O.Factors v
      excludes = O.no-second-lift v restriction-zero PT.∣ data₁ ∣₁
    theorem : Witness (cofib∙ (f .fst)) (2 + k) (suc j) bound → PT.∥ NonzeroCycle ∥₁
    theorem w = PT.map from-data (choose w)
