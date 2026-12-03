{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableEMLayerSquareSpan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ¬-<-zero; ≤-+-≤; ≤-trans)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (FinData≃Fin)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations)
open import HopfInvariantOne.Algebra.CosimplicialDifferential using (module Summation)
import HopfInvariantOne.Geometry.StableEMLayerCoordinates as Coordinates
import HopfInvariantOne.Geometry.StableSingleEMSquareSpan as Single

module At {X : Pointed₀} {L : EMCoordinates} (obs : Observations X L) (n m k : ℕ)
  (conn : isConnected (suc n) (typ X))
  (fiber-range : ∀ j → suc n ≤ EMCoordinates.degree L j)
  (map-range : ∀ j → suc m ≤ EMCoordinates.degree L j)
  (simple : ∀ j → 2 ≤ EMCoordinates.degree L j)
  (minimum : ∀ j → suc k ≤ EMCoordinates.degree L j) where
  open EMCoordinates L
  module P = Coordinates.Layer obs n m k conn fiber-range map-range simple minimum using (layer; projection; module In)
  module S = Single.At (Fin count) degree P.layer using (module Tm; module E; module Generator)
  generator : S.E.Generators S.Tm.H
  generator j = coHomFun∙ (degree j) (P.projection j) ST.∣ idfun∙ _ ∣₂
  module R = S.Tm.Read generator using (Covered; add; eval)
  module In (d : ℕ) (stable : d < suc k + suc k) (inside : d ≤ n + m) where
    module C = P.In ℤ/2 d stable inside using (H; represents; sum; module C)
    private
      one : (a : ℕ) (pos : suc k ≤ a) (f : P.layer →∙ EM∙ ℤ/2 a)
        (s : S.E.Term a) (h : R.eval s ≡ coHomFun∙ a f ST.∣ idfun∙ _ ∣₂)
        (z : coHomRed d ℤ/2 (EM∙ ℤ/2 a)) → R.Covered (coHomFun∙ d f z)
      one zero pos = Empty.rec (¬-<-zero pos)
      one (suc a) pos f s h = S.Generator.covers generator a f s h d (≤-trans stable (≤-+-≤ pos pos))
      finite : (l : ℕ) (z : F.Fin l → C.H .fst) → ((i : F.Fin l) → R.Covered (z i))
        → R.Covered (Summation.sumFin C.H l z)
      finite zero z h = PT.∣ S.E.zero-term , refl ∣₁
      finite (suc l) z h = R.add (h F.zero) (finite l (λ i → z (F.suc i)) (λ i → h (F.suc i)))
    abstract
      covers : (x : coHomRed d ℤ/2 P.layer) → R.Covered x
      covers x with C.represents x
      ... | v , path = subst R.Covered path (finite count _ (λ i →
        let j = FinData≃Fin count .fst i in one (degree j) (minimum j) (P.projection j) (S.E.generator j) refl (v j)))
