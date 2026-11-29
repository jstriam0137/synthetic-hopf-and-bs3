{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.PositiveHopf where

-- The actual original PositiveHopf consumer, uniformly for the complex,
-- quaternionic and octonionic inputs. No associativity is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as Trunc
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Hopf.Spheres.Index
import Hopf.Spheres.PositiveHopf as Original

private
  projection-basepoint : (a : PositiveCase) (e : Sphere (positive-case a))
    (raw : Sphere (positive-case a) → Sphere (positive-case a) → Sphere (positive-case a))
    (leftAtUnit : isEquiv (raw e))
    (rightAtUnit : isEquiv (λ x → raw x e))
    → Original.Construction.projection a e raw leftAtUnit rightAtUnit
        (ptSn (suc (sphere-dimension (positive-case a) + sphere-dimension (positive-case a))))
      ≡ ptSn (suc (sphere-dimension (positive-case a)))
  projection-basepoint complex⁺ e raw leftAtUnit rightAtUnit =
    U.projectionTotal (north , e)
    where module U = Original.Construction complex⁺ e raw leftAtUnit rightAtUnit
  projection-basepoint quaternionic⁺ e raw leftAtUnit rightAtUnit =
    U.projectionTotal (north , e)
    where module U = Original.Construction quaternionic⁺ e raw leftAtUnit rightAtUnit
  projection-basepoint octonionic⁺ e raw leftAtUnit rightAtUnit =
    U.projectionTotal (north , e)
    where module U = Original.Construction octonionic⁺ e raw leftAtUnit rightAtUnit

-- The calibration travels with the degree equivalence; keep its inverse
-- opaque so reading coordinates does not normalize the degree proof.
abstract
  degree-basis : (n : ℕ) → GroupEquiv ℤGroup (π'Gr n (S₊∙ (suc n)))
  degree-basis n = invGroupEquiv (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))

  degree-basis-agrees : (n : ℕ)
    → degree-basis n ≡ invGroupEquiv (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))
  degree-basis-agrees n = refl

  degree-basis-at-one : (n : ℕ)
    → equivFun (fst (degree-basis n)) (pos 1) ≡ ∣ idfun∙ (S₊∙ (suc n)) ∣₂
  degree-basis-at-one n =
    sym (cong (invEq (fst (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))))
              (πₙ'Sⁿ≅ℤ-idfun∙ n))
    ∙ retEq (fst (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))) ∣ idfun∙ _ ∣₂

module Construction (a : PositiveCase) (e : Sphere (positive-case a))
  (raw : Sphere (positive-case a) → Sphere (positive-case a) → Sphere (positive-case a))
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  n = sphere-dimension (positive-case a)
  Source = S₊∙ (suc (n + n))
  Base = S₊∙ (suc n)
  module Uniform = Original.Construction a e raw leftAtUnit rightAtUnit

  projection-pointed : Source →∙ Base
  fst projection-pointed = Uniform.projection
  snd projection-pointed = projection-basepoint a e raw leftAtUnit rightAtUnit

  module LES = π'LES projection-pointed

  -- These are the actual map and its actual homotopy class.
  hopf-class : π' (suc (n + n)) Base
  hopf-class = ∣ projection-pointed ∣₂

  projection-hom : GroupHom (π'Gr (n + n) Source) (π'Gr (n + n) Base)
  projection-hom = LES.A→B (n + n)

  projection-on-identity : fst projection-hom ∣ idfun∙ Source ∣₂ ≡ hopf-class
  projection-on-identity = cong ∣_∣₂ (∘∙-idˡ projection-pointed)

  degree-to-hopf : GroupHom ℤGroup (π'Gr (n + n) Base)
  degree-to-hopf = compGroupHom
    (GroupEquiv→GroupHom (degree-basis (n + n))) projection-hom

  degree-one-is-hopf : fst degree-to-hopf (pos 1) ≡ hopf-class
  degree-one-is-hopf =
    cong (fst projection-hom) (degree-basis-at-one (n + n))
    ∙ projection-on-identity

  -- A pointed spherical fibre is available merely. This is enough for
  -- proposition-valued consequences; it is not a chosen global chart.
  fibre-merely-pointed-sphere : ∥ LES.fib ≃∙ S₊∙ n ∥₁
  fibre-merely-pointed-sphere = Trunc.rec squash₁
    (λ chart → Trunc.rec2 squash₁
      (λ p q → ∣ chart , sym p ∙ q ∣₁)
      (Uniform.reachable (equivFun chart (pt LES.fib)))
      (Uniform.reachable (ptSn n)))
    (Uniform.fibersMerely (pt Base))

  fibre-groups-merely-spherical : (k : ℕ)
    → ∥ GroupEquiv (π'Gr k LES.fib) (π'Gr k (S₊∙ n)) ∥₁
  fibre-groups-merely-spherical k =
    Trunc.map (π'Iso k) fibre-merely-pointed-sphere

  suspended-hopf-class : π' (suc (suc (n + n))) (S₊∙ (suc (suc n)))
  suspended-hopf-class = suspMapπ' (n + n) hopf-class

  suspended-degree-to-hopf : GroupHom ℤGroup
    (π'Gr (suc (n + n)) (S₊∙ (suc (suc n))))
  suspended-degree-to-hopf =
    compGroupHom degree-to-hopf (suspMapπ'Hom (n + n))

  suspended-degree-one-is-hopf :
    fst suspended-degree-to-hopf (pos 1) ≡ suspended-hopf-class
  suspended-degree-one-is-hopf = cong (suspMapπ' (n + n)) degree-one-is-hopf
