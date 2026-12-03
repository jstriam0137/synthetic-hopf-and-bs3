{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialLoopLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomRedGr; 0ₕ)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinRadialLayer as H
import HopfInvariantOne.Geometry.ColoredJoinLoopCoefficients as Loop
import HopfInvariantOne.Geometry.ColoredJoinRadialGenerators as Gen
import HopfInvariantOne.Geometry.ColoredJoinLayerCohomology as Along

module At (B : Type₀) (b₀ : B) (m s t : ℕ) where
  module R = H.At B b₀ m s t using (coordinates; P; T; module X)
  module J = Loop.At B b₀ t ℤ/2 using (pull; module P)
  module G (u : R.T) = Gen.Row B b₀ m s t u using (insert; at-source; elsewhere)
  A = coHomGr t ℤ/2 (J.P.A.Loops s)
  Y = coHomRedGr (s + t) ℤ/2 R.X.Layer
  gen : R.T → A .fst → Y .fst
  gen u x = G.insert u (J.pull u .fst .fst x)
  abstract
    coordinates : AbGroupEquiv Y (ΠAbGroup {X = R.T} λ _ → A)
    coordinates = compGroupEquiv R.coordinates (Along.pointwise λ u → invGroupEquiv (J.pull u))
    diagonal : (u : R.T) (z : A .fst) → coordinates .fst .fst (gen u z) u ≡ z
    diagonal u z = cong (invEq (J.pull u .fst)) (G.at-source u (J.pull u .fst .fst z)) ∙ retEq (J.pull u .fst) z
    off-diagonal : (u v : R.T) (z : A .fst) → (u ≡ v → ⊥) → coordinates .fst .fst (gen u z) v ≡ 0ₕ t
    off-diagonal u v z neq = cong (invEq (J.pull v .fst)) (G.elsewhere u v neq (J.pull u .fst .fst z))
      ∙ IsGroupHom.pres1 (invGroupEquiv (J.pull v) .snd)
    read : (u : R.T) (z : Y .fst) → coordinates .fst .fst z u ≡ invEq (J.pull u .fst) (R.coordinates .fst .fst z u)
    read u z = refl
