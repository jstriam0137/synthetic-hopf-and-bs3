{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricLayerWordCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; _≤_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomGr; coHom≅coHomRed)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations)
import HopfInvariantOne.Geometry.StableFreeEMLayer as Free
import HopfInvariantOne.Geometry.StableLayerWordCoordinates as Words

module At {X : Pointed₀} {L : EMCoordinates} (obs : Observations X L) (n m k : ℕ)
  (conn : isConnected (suc n) (typ X)) (fiber-range : ∀ j → suc n ≤ EMCoordinates.degree L j)
  (map-range : ∀ j → suc m ≤ EMCoordinates.degree L j) (simple : ∀ j → 2 ≤ EMCoordinates.degree L j)
  (minimum : ∀ j → suc k ≤ EMCoordinates.degree L j) where
  module G = Free.At obs n m k conn fiber-range map-range simple minimum
  open EMCoordinates L
  layer = G.P.layer
  module In (d : ℕ) (stable : d < suc k + suc k) (inside : d ≤ n + m) where
    module F = G.In d stable inside
    module B = Words.At count degree d
    read : AbGroupEquiv (coHomRedGr d ℤ/2 layer) B.V
    read = compGroupEquiv (invGroupEquiv F.equivalence) B.coordinates
    actual : B.Label → coHomRedGr d ℤ/2 layer .fst
    actual (j , w) = F.word j w
    private
      inverse-on-word : (i : B.Label) → invEq (F.equivalence .fst) (actual i) ≡ B.single i
      inverse-on-word (j , w) = cong (invEq (F.equivalence .fst)) (sym (F.on-word j w)) ∙ retEq (F.equivalence .fst) _
    selected : (i : B.Label) → read .fst .fst (actual i) i ≡ true
    selected i = cong (λ v → B.coordinates .fst .fst v i) (inverse-on-word i) ∙ B.selected i
    elsewhere : (i j : B.Label) → ¬ (i ≡ j) → read .fst .fst (actual i) j ≡ false
    elsewhere i j ne = cong (λ v → B.coordinates .fst .fst v j) (inverse-on-word i) ∙ B.other i j ne
  module Positive (s : ℕ) (stable : suc s < suc k + suc k) (inside : suc s ≤ n + m) where
    module I = In (suc s) stable inside
    reduce = coHom≅coHomRed s ℤ/2 layer
    read : AbGroupEquiv (coHomGr (suc s) ℤ/2 (typ layer)) I.B.V
    read = compGroupEquiv reduce I.read
    actual : (i : I.B.Label) → coHomGr (suc s) ℤ/2 (typ layer) .fst
    actual = λ i → invEq (reduce .fst) (I.actual i)
    selected : (i : I.B.Label) → read .fst .fst (actual i) i ≡ true
    selected i = cong (λ u → I.read .fst .fst u i) (secEq (reduce .fst) (I.actual i)) ∙ I.selected i
    elsewhere : (i j : I.B.Label) → ¬ (i ≡ j) → read .fst .fst (actual i) j ≡ false
    elsewhere i j ne = cong (λ u → I.read .fst .fst u j) (secEq (reduce .fst) (I.actual i)) ∙ I.elsewhere i j ne
