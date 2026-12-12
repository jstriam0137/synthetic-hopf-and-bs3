{-# OPTIONS --safe --cubical --guardedness #-}
module GeometryReplay where
import BS3OctonionicClutching as Clutch
import BS3OctonionicLaw as Meridian
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
import Cubical.HITs.SetTruncation as ST
import HopfLoopPowerDegree
open import BS3OctonionicProjection using (projection)

module Signed (d n : ℕ) (h : S₊∙ (suc n) →∙ S₊∙ (suc d)) where
  module P = HopfLoopPowerDegree.On d n h
  DegreeAt : ℕ → Type₀
  DegreeAt k = fst (GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (suc d))) ST.∣ P.adjoint k ∣₂ ≡ pos k
  orientation : (k : ℕ) → DegreeAt k
  orientation = P.degree

module Actual = Signed 7 14 projection
degree-48 : Actual.DegreeAt 48
degree-48 = Actual.orientation 48
degree-80 : Actual.DegreeAt 80
degree-80 = Actual.orientation 80
