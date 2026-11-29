{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.UniversalAngularNormalization where

-- A single universal marked angular path, retaining the transported
-- half-turn equation.  The chosen auxiliary endpoint law is produced
-- by this path; no equality of arbitrary cocycles is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.HITs.Susp
import Cubical.HITs.Truncation as Tr
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.CircleTruncation
import SyntheticGeometry.BS3.Polar.EndpointMarks as Marks
import SyntheticGeometry.BS3.Polar.AngularPathAlgebra as Algebra

module Construction (T : TwoPointSets) where
  C = polar-origin T
  A = polar-coeff T
  b = polar-point T
  k : A
  k = Tr.∣ south ∣ₕ

  Cross : {k : A} → (C ≃ (b ≡ k)) → Type₀
  Cross e = polar-halfturn T ∙ e .fst north ≡ e .fst south

  Bundle : A → Type₀
  Bundle k = Σ (C ≃ (b ≡ k)) Cross

  Total : Type₀
  Total = Σ A Bundle

  start : Bundle k
  start = equator-at-poles C (polar-origin-circle T) ,
    Algebra.cross (meridian C north) (meridian C south)

  base-path : k ≡ b
  base-path = sym (meridian C north)

  shifted : Bundle b
  shifted = subst Bundle base-path start

  shifted-coordinate : (x : C) → shifted .fst .fst x ≡ polar-radius T .fst .fst x
  shifted-coordinate x = sym (substCommSlice Bundle (λ k → b ≡ k)
    (λ k u → u .fst .fst x) base-path start)
    ∙ substInPathsL base-path (meridian C x)

  shifted-equiv : shifted .fst ≡ polar-radius T .fst
  shifted-equiv = Σ≡Prop (λ f → isPropIsEquiv f) (funExt shifted-coordinate)

  endpoint-law : polar-halfturn T ∙ polar-radius T .fst .fst north
    ≡ polar-radius T .fst .fst south
  endpoint-law = subst Cross shifted-equiv (shifted .snd)

  finish : Bundle b
  finish = polar-radius T .fst , endpoint-law

  universal-path : Path Total (k , start) (b , finish)
  universal-path = (λ i → base-path i , subst-filler Bundle base-path start i)
    ∙ (λ i → b , shifted-equiv i , subst-filler Cross shifted-equiv (shifted .snd) i)

  marks : Total → Marks.Index
  marks (k , e , c) = T , k , e .fst north , e .fst south , c

  normalized : Marks.Marks T
  normalized = b , polar-radius T .fst .fst north , polar-radius T .fst .fst south , endpoint-law
