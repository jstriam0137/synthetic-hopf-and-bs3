{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FiniteStageGhostPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Continuation.SphericalGhostPairing as Sphere
import HopfInvariantOne.Geometry.RelativeCofiberFiberClass as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Layer
import HopfInvariantOne.Geometry.FiniteLayerEvaluationDuality as Coordinates

-- A degreewise cohomology ghost in the right factor annihilates the
-- actual spherical pairing into any finite EM layer. No comparison
-- between the mixed product map and the Milnor product is needed here.
module At {A B C X : Pointed₀} {L : EMCoordinates} (obs : Observations X L)
  (f : B →∙ C) (μ : A ⋀∙ C →∙ fiber∙ (Stage.projection {X = X} {L = L} obs))
  (p q : ℕ) (kills : Kills f (2 + q)) where
  private
    proj = Stage.projection {X = X} {L = L} obs
    k = (2 + p) + q
    module G = AbGroupStr (πAb k (fiber∙ proj) .snd)
    module F = Fiber.At proj k using (evaluates; pull)
    module R = Coordinates.StageAgreement {X = X} {L = L} obs using (generic-coordinate-equivalence; module E)
    coordinates = R.generic-coordinate-equivalence k
  module On (x : πAb p A .fst) (v : πAb q B .fst) where
    private
      y = πAbMap q f .fst v
      z = Pair.Smash.pairing {A = A} {B = C} {C = fiber∙ proj} p q μ x y
      evaluate-zero : (u : coHomRed (3 + k) ℤ/2 (PointedArrow.Cofiber proj)) →
        Layer.relative-evaluation k proj u .fst z ≡ fzero
      evaluate-zero u = F.evaluates u z
        ∙ Sphere.At.On.zero {A = A} {B = B} {C = C} {T = fiber∙ proj} f μ p q kills x v (F.pull u)

    zero : z ≡ G.0g
    zero = sym (retEq (coordinates .fst) z) ∙ cong (invEq (coordinates .fst))
      (funExt (λ j → funExt (λ e → evaluate-zero (R.E.cofiber-coordinate-class k j e)))
        ∙ sym (IsGroupHom.pres1 (coordinates .snd))) ∙ retEq (coordinates .fst) G.0g
