{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OperationDualDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as L
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.GradedSquareSpan as G
import HopfInvariantOne.Geometry.FiniteResolutionCoefficients as E
import HopfInvariantOne.Geometry.SteenrodIndecomposableDual as Op
import HopfInvariantOne.Comparison.Homology as Homology

module Step {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Z) (N : ℕ) where
  private
    P = PointedArrow.Cofiber f
    Q = PointedArrow.Cofiber g
    module S = Op.At Q (suc N) using (G; eval; tests)
    module T = Op.At P N using (G; eval; equal)
    Δ = L.Differential.differential f g ℤ/2
  precompose : AbGroupHom S.G T.G
  precompose .fst v .fst = compGroupHom (Δ N) (v .fst)
  precompose .fst v .snd = funExt λ { (d , i , p , x) →
    cong (v .fst .fst) (E.layer-differential-degree f g p _
      ∙ cong (reduced-degree-map (cong suc p)) (G.SquareMap.commutes (R.layer-map f g) d (suc i) x))
    ∙ funExt⁻ (v .snd) (suc d , i , cong suc p , Δ d .fst x) }
  precompose .snd = makeIsGroupHom λ v w → T.equal (precompose .fst (AbGroupStr._+_ (S.G .snd) v w))
    (AbGroupStr._+_ (T.G .snd) (precompose .fst v) (precompose .fst w)) λ x → refl

module Three {W X Y Z : Pointed₀} (f : W →∙ X) (g : X →∙ Y) (h : Y →∙ Z) (N : ℕ) where
  module A = Op.At (PointedArrow.Cofiber h) (suc (suc N)) using (G; eval)
  module B = Op.At (PointedArrow.Cofiber g) (suc N) using (G)
  module C = Op.At (PointedArrow.Cofiber f) N using (G; equal)
  module T = L.Consecutive f g h ℤ/2 N using (differential-square-zero)
  module H = Homology.ShortComplex
  complex : Homology.ShortComplex ℓ-zero
  H.Incoming complex = A.G
  H.Middle complex = B.G
  H.Outgoing complex = C.G
  H.incoming complex = Step.precompose g h (suc N)
  H.outgoing complex = Step.precompose f g N
  H.square-zero complex v = C.equal _ _ λ x →
    cong (v .fst .fst) (T.differential-square-zero x) ∙ IsGroupHom.pres1 (v .fst .snd)
