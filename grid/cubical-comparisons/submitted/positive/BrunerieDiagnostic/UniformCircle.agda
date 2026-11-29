{-# OPTIONS --safe --cubical --lossy-unification #-}
module BrunerieDiagnostic.UniformCircle where

-- This uses the EXACT generic consumer used by Hopf.Spheres.Complex:
-- PositiveHopf.Construction complex⁺, with the raw product and its two
-- unit translations.  The pointed map below is its actual projection.
-- It neither assumes a pi3 isomorphism nor replaces the projection by
-- the library's independently constructed circle Hopf map.
-- The expensive finite-carrier factory is not imported by this module.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int using (ℤ; abs)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.S1 using (S¹; isGroupoidS¹)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north)
import Cubical.HITs.PropositionalTruncation as Trunc
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Hopf.Spheres.Index using (complex⁺)
import Hopf.Spheres.PositiveHopf as PositiveHopf
import BrunerieDiagnostic.CircleFiber as CircleFiber
import BrunerieDiagnostic.Coordinates as Coordinates

module Construction (e : S¹) (raw : S¹ → S¹ → S¹)
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  module Uniform = PositiveHopf.Construction
    complex⁺ e raw leftAtUnit rightAtUnit

  -- The total-space equivalence sends every northern fibre point to
  -- the standard point of S³; this computes from join→Sphere on inl.
  total-basepoint : equivFun Uniform.totalEquiv (north , e) ≡ north
  total-basepoint = refl

  projection-pointed : S₊∙ 3 →∙ S₊∙ 2
  fst projection-pointed = Uniform.projection
  snd projection-pointed =
    sym (cong Uniform.projection total-basepoint)
    ∙ Uniform.projectionTotal (north , e)

  -- A merely specified circle fibre is sufficient: being a 1-type is
  -- a proposition, so no global fibre trivialization is chosen.
  fiber-is-groupoid : isGroupoid (fiber Uniform.projection north)
  fiber-is-groupoid = Trunc.rec (isPropIsOfHLevel 3)
    (λ chart → isOfHLevelRespectEquiv 3 (invEquiv chart) isGroupoidS¹)
    (Uniform.fibersMerely north)

  module Fiber = CircleFiber.GroupoidFiber
    projection-pointed fiber-is-groupoid

  projection-pi3-equivalence :
    GroupEquiv (π'Gr 2 (S₊∙ 3)) (π'Gr 2 (S₊∙ 2))
  projection-pi3-equivalence = Fiber.pi3-sphere-group-equivalence

  -- The direction is Z → pi3(S²), so its inverse reads coordinates.
  uniform-basis-formula : GroupEquiv ℤGroup (π'Gr 2 (S₊∙ 2))
  uniform-basis-formula = compGroupEquiv
    (invGroupEquiv (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ 2)))
    projection-pi3-equivalence

  -- Keep the LES inverse opaque when reading an integer coordinate.
  -- Otherwise conversion may try to normalize that large inverse on
  -- the concrete Whitehead square before using a comparison proof.
  -- The following checked equality retains the precise projection formula.
  abstract
    uniform-basis : GroupEquiv ℤGroup (π'Gr 2 (S₊∙ 2))
    uniform-basis = uniform-basis-formula

    uniform-basis-agrees-with-projection : uniform-basis ≡ uniform-basis-formula
    uniform-basis-agrees-with-projection = refl

  module Integral = Coordinates.IntegralCoordinates (π'Gr 2 (S₊∙ 2))

  uniform-coordinate : π' 3 (S₊∙ 2) → ℤ
  uniform-coordinate = Integral.coordinate uniform-basis

  uniform-absolute-coordinate : π' 3 (S₊∙ 2) → ℕ
  uniform-absolute-coordinate = Integral.absolute-coordinate uniform-basis

  absolute-coordinate-transfer :
    (reference : GroupEquiv ℤGroup (π'Gr 2 (S₊∙ 2)))
    (x : π' 3 (S₊∙ 2)) (n : ℕ)
    → Integral.absolute-coordinate reference x ≡ n
    → uniform-absolute-coordinate x ≡ n
  absolute-coordinate-transfer reference x n =
    Integral.transfer-absolute-value reference uniform-basis x n
