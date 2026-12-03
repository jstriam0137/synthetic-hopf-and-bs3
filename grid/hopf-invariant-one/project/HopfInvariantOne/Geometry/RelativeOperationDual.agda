{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeOperationDual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (zero-<suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.FiniteResolutionCoefficients as Coeff
import HopfInvariantOne.Geometry.EvaluationBilinearity as Bilinear
import HopfInvariantOne.Geometry.EvaluationOperations as Ops
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as EM
import HopfInvariantOne.Geometry.SteenrodIndecomposableDual as Op
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)

module At {X : Pointed₀} {L : EMCoordinates} (obs : Observations X L) (n : ℕ) where
  open EMCoordinates L using (degree; count)
  module C = Coeff.StageExpressions obs using (module S; module R; generators; generator-degree)
  module R = C.R using (module R; module C; evaluation-computation; cofiber-coordinate-class)
  Q = R.R.E.layer
  module D = Op.At Q (3 + n)
  module G = D.Generated.By (Fin count) degree C.generators using (values; Complete; faithful)
  π = πAb n (fiber∙ C.S.projection)
  private
    module B = Bilinear.Pairing (suc n) {X = Q} using (evaluate-cohom-hom)
    module O = Ops.Evaluation (suc n) {X = Q} using (positive-square-zero)
    module E = EM.Evaluation ℤ/2 (suc n) using (evaluate)
  relative = R.R.relative-to-layer n
  evaluating : AbGroupHom π D.G
  evaluating .fst x .fst = B.evaluate-cohom-hom (relative .fst x)
  evaluating .fst x .snd = funExt λ { (d , i , p , z) → O.positive-square-zero d (suc i) zero-<suc p z (relative .fst x) }
  evaluating .snd = makeIsGroupHom λ x y → D.equal _ _ λ z →
    cong (E.evaluate z .fst) (IsGroupHom.pres· (relative .snd) x y)
    ∙ IsGroupHom.pres· (E.evaluate z .snd) _ _
  coordinates = R.C.relative-equivalence n
  computes : (x : π .fst) → G.values (evaluating .fst x) ≡ coordinates .fst .fst x
  computes x = funExt λ j → funExt λ p →
    cong (λ z → E.evaluate z .fst (relative .fst x)) (C.generator-degree n j p) ∙ R.evaluation-computation n x j p
  equivalence : G.Complete → AbGroupEquiv π D.G
  equivalence coverage .fst = isoToEquiv (iso (evaluating .fst) back sec ret)
    where
    back : D.G .fst → π .fst
    back v = invEq (coordinates .fst) (G.values v)
    sec : (v : D.G .fst) → evaluating .fst (back v) ≡ v
    sec v = G.faithful coverage _ v (computes (back v) ∙ secEq (coordinates .fst) (G.values v))
    ret : (x : π .fst) → back (evaluating .fst x) ≡ x
    ret x = cong (invEq (coordinates .fst)) (computes x) ∙ retEq (coordinates .fst) x
  equivalence coverage .snd = evaluating .snd
