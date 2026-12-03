{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StableEMLayerCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (FinData≃Fin)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙; coHomHom∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; EMProduct; Observations; module Stage)
open import HopfInvariantOne.Algebra.CosimplicialDifferential using (module HomSummation; module Summation)
import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
import HopfInvariantOne.Geometry.FiniteEMCohomologyRange as Old
import HopfInvariantOne.Geometry.StableFiniteProjectionSum as Sum
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module Product (L : EMCoordinates) (k : ℕ) (minimum : ∀ j → suc k ≤ EMCoordinates.degree L j) where
  open EMCoordinates L
  module P = Old.Coordinates L k minimum using (family; connected)
  module In (G : AbGroup ℓ-zero) (d : ℕ) (stable : d < suc k + suc k) =
    Sum.At G d k stable count P.family P.connected

module Layer {X : Pointed₀} {L : EMCoordinates} (obs : Observations X L) (n m k : ℕ)
  (conn : isConnected (suc n) (typ X))
  (fiber-range : ∀ j → suc n ≤ EMCoordinates.degree L j) (map-range : ∀ j → suc m ≤ EMCoordinates.degree L j)
  (simple : ∀ j → 2 ≤ EMCoordinates.degree L j) (minimum : ∀ j → suc k ≤ EMCoordinates.degree L j) where
  open EMCoordinates L
  module S = Stage obs using (projection; layer-evaluation)
  module R = Conn.StageConnectivity.Range obs n m conn fiber-range map-range simple using (layer-cohomology-equivalence)
  module P = Product L k minimum using (module P; module In)
  layer = cofib∙ (S.projection .fst)
  projection : (j : Fin count) → layer →∙ P.P.family j
  projection j = ((λ x → x j) , refl) ∘∙ S.layer-evaluation
  module In (G : AbGroup ℓ-zero) (d : ℕ) (stable : d < suc k + suc k) (inside : d ≤ n + m) where
    module C = P.In G d stable using (equivalence; chart; family; projection; synthesize)
    H = coHomRedGr d G layer
    private
      module F = Exact.Functor G d using (compose)
      e = FinData≃Fin count .fst
      Q = R.layer-cohomology-equivalence G d inside
    equivalence : AbGroupEquiv C.family H
    equivalence = compGroupEquiv C.equivalence Q
    sum : C.family .fst → H .fst
    sum v = Summation.sumFin H count (λ j → coHomFun∙ d (projection (e j)) (v (e j)))
    abstract
      formula : (v : C.family .fst) → equivalence .fst .fst v ≡ sum v
      formula v = HomSummation.preserves-sum (coHomHom∙ d S.layer-evaluation) count _
        ∙ Summation.sum-cong H count _ _ (λ j → F.compose S.layer-evaluation (C.projection (e j)) (v (e j)))
      represents : (x : H .fst) → Σ[ v ∈ C.family .fst ] sum v ≡ x
      represents x = invEq (equivalence .fst) x , sym (formula _) ∙ secEq (equivalence .fst) x
