{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.PolygonSemicircles where

-- A signed pair of walks through every point supplies actual suspension
-- charts.  Only the proposition that one complete tour is an equivalence
-- is eliminated; its geometric map and all endpoint readbacks are fixed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Susp
import Cubical.HITs.Join as Join
open import Cubical.Homotopy.Connected using (isConnectedPath)
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.CircleTruncation
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.Semicircles as Semicircles

module Arcs (T : TwoPointSets) (C : Type₀) (a : C → C)
  (arc : (s : T .fst) (y : C) → y ≡ a y) where

  polygon-semicircle-fold : (y : C) → Susp (T .fst) → C
  polygon-semicircle-fold y north = y
  polygon-semicircle-fold y south = a y
  polygon-semicircle-fold y (merid s i) = arc s y i

  polygon-tour : (y : C) (labels : Bool ≃ T .fst) → S¹ → C
  polygon-tour y labels base = y
  polygon-tour y labels (loop i) = (arc (labels .fst true) y ∙ sym (arc (labels .fst false) y)) i

  Tour : Type₀
  Tour = PT.∥ Σ[ y ∈ C ] Σ[ labels ∈ Bool ≃ T .fst ] isEquiv (polygon-tour y labels) ∥₁

  tour-circle : Tour → CircleModel C
  tour-circle = PT.map (λ { (y , labels , e) → invEquiv (polygon-tour y labels , e) })

  private
    around : (labels : Bool ≃ T .fst) → S¹ ≃ Susp (T .fst)
    around labels = compEquiv S¹≃SuspBool
      (isoToEquiv (IsoType→IsoSusp (equivToIso (compEquiv notEquiv labels))))

    fold-tour : (y : C) (labels : Bool ≃ T .fst)
      → polygon-semicircle-fold y ∘ around labels .fst ≡ polygon-tour y labels
    fold-tour y labels = funExt λ
      { base → refl
      ; (loop i) → λ j → congFunct
          (polygon-semicircle-fold y ∘ suspFun (labels .fst ∘ not))
          (merid false) (sym (merid true)) j i
      }

    fold-is-equiv-at : (y : C) (labels : Bool ≃ T .fst)
      → isEquiv (polygon-tour y labels) → isEquiv (polygon-semicircle-fold y)
    fold-is-equiv-at y labels e = rCancelIsEquiv (polygon-semicircle-fold y)
      (around labels .fst) (subst isEquiv (sym (fold-tour y labels)) e) (around labels .snd)

  polygon-semicircles : Tour → (y : C) → isEquiv (polygon-semicircle-fold y)
  polygon-semicircles tour y = PT.rec (isPropIsEquiv (polygon-semicircle-fold y))
    (λ { (y₀ , labels , e) → Trunc.rec (isPropIsEquiv (polygon-semicircle-fold y))
      (λ p → subst (λ y → isEquiv (polygon-semicircle-fold y)) p (fold-is-equiv-at y₀ labels e))
      (isConnectedPath 1 (circle-connected C (tour-circle tour)) y₀ y .fst) }) tour

  module WithTour (tour : Tour) where
    polygon-chart : (y : C) → C ≃ Susp (T .fst)
    polygon-chart y = invEquiv (polygon-semicircle-fold y , polygon-semicircles tour y)

    polygon-north : (y : C) → polygon-chart y .fst y ≡ north
    polygon-north y = retEq (polygon-semicircle-fold y , polygon-semicircles tour y) north

    polygon-south : (y : C) → polygon-chart y .fst (a y) ≡ south
    polygon-south y = retEq (polygon-semicircle-fold y , polygon-semicircles tour y) south

    module Polar = Semicircles.Signed T C (tour-circle tour) a
      polygon-chart polygon-north polygon-south

    open Polar public using
      (polar-semicircle-class; polar-semicircle-chart; polar-semicircle-antipode;
       polar-semicircle-sphere; polar-semicircle-sphere-antipode)

    polygon-polar-chart : (V : Type₀) (anti : V → V)
      (sphere-chart : V ≃ Join.join (T .fst) C)
      (commutes : (v : V) → sphere-chart .fst (anti v)
        ≡ Join.join→ (polar-swap T .fst) a (sphere-chart .fst v))
      → PolarChart V anti
    polygon-polar-chart V anti sphere-chart commutes =
      polar-semicircle-class , compEquiv sphere-chart polar-semicircle-sphere ,
      (λ v → cong (polar-semicircle-sphere .fst) (commutes v)
        ∙ polar-semicircle-sphere-antipode (sphere-chart .fst v))
