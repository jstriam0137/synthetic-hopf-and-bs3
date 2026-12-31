{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MappedFibreProjection where

-- Let gq be a composite and let Z model the fibre of q.
-- The map Z → fib(gq) lies over the original projection. Every
-- map from a test space with no cohomology in fib(g) factors
-- through this map, including the nullhomotopy in its data.

open import Cubical.Foundations.Prelude
import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Serre.IntervalFiberTriangle using (module Construction)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
open import LoopFiberBoundary using (proj)

Null : Pointed₀ → Pointed₀ → Type
Null X Y = (f : X →∙ Y) → T.∥ f ≡ const∙ _ _ ∥₁

module At {A D X Z : Pointed₀} (q : A →∙ D) (e : Z ≃∙ fiber∙ q) where
  j = proj q ∘∙ ≃∙map e

  abstract
    factors : (v : X →∙ A) → q ∘∙ v ≡ const∙ _ _ →
      Σ[ w ∈ (X →∙ Z) ] j ∘∙ w ≡ v
    factors v h = r , ∘∙-assoc (proj q) (≃∙map e) r
      ∙ cong (proj q ∘∙_) (Iso.sec (pre∘∙equiv e) L.pointed-lift) ∙ L.lift-square
      where
      module L = PointedLift q v h
      r : X →∙ Z
      r = ≃∙map (invEquiv∙ e) ∘∙ L.pointed-lift

  module Across {B : Pointed₀} (g : D →∙ B) where
    module C = Construction q g
    target = fiber∙ (g ∘∙ q)
    liftZ : Z →∙ target
    liftZ = proj C.restrict ∘∙ (≃∙map (invEquiv∙ C.equivalence) ∘∙ ≃∙map e)

    abstract
      reads : isHomogeneous A → proj (g ∘∙ q) ∘∙ liftZ ≡ j
      reads homogeneous = →∙Homogeneous≡ homogeneous (funExt λ z → cong fst
        (Cubical.Foundations.Equiv.secEq (fst C.equivalence) (fst (fst e) z)))

      onto : Null X (fiber∙ g) → (v : X →∙ target) →
        T.∥ Σ[ w ∈ (X →∙ Z) ] liftZ ∘∙ w ≡ v ∥₁
      onto n v = T.map lift-v (n (C.restrict ∘∙ v))
        where
        lift-v : C.restrict ∘∙ v ≡ const∙ _ _ → Σ[ w ∈ (X →∙ Z) ] liftZ ∘∙ w ≡ v
        lift-v h = r , ∘∙-assoc (proj C.restrict) (≃∙map f ∘∙ ≃∙map e) r
          ∙ cong (proj C.restrict ∘∙_) (∘∙-assoc (≃∙map f) (≃∙map e) r
            ∙ cong (≃∙map f ∘∙_) (Iso.sec (pre∘∙equiv e) m)
            ∙ Iso.sec (pre∘∙equiv f) L.pointed-lift)
          ∙ L.lift-square
          where
          module L = PointedLift C.restrict v h
          f : fiber∙ q ≃∙ fiber∙ C.restrict
          f = invEquiv∙ C.equivalence
          m : X →∙ fiber∙ q
          m = ≃∙map (invEquiv∙ f) ∘∙ L.pointed-lift
          r : X →∙ Z
          r = ≃∙map (invEquiv∙ e) ∘∙ m
