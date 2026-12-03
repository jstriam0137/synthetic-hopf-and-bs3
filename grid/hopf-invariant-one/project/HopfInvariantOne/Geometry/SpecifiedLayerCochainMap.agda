{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SpecifiedLayerCochainMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Map
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Ex
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as Seq
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Layer
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

-- The layer homomorphism is determined by the full pointed square of
-- attaching arrows. It is contravariant on the chosen finite towers.
module Arrow {A B U V : Pointed₀} (f : A →∙ B) (g : U →∙ V)
  (a : A →∙ U) (b : B →∙ V) (sq : b ∘∙ f ≡ g ∘∙ a) where
  private
    module F = Cof.PointedArrow f using (Cofiber; quotient)
    module G = Cof.PointedArrow g using (Cofiber; quotient)
    module E = Map.Construction f g a b sq using (map; quotient-square)
    module C (d : ℕ) = Ex.Functor ℤ/2 d using (compose)
  map : (d : ℕ) → AbGroupHom (coHomRedGr d ℤ/2 G.Cofiber) (coHomRedGr d ℤ/2 F.Cofiber)
  map d = coHomHom∙ d E.map
  abstract
    augmented : (d : ℕ) (x : coHomRed d ℤ/2 G.Cofiber) →
      coHomFun∙ d F.quotient (map d .fst x) ≡ coHomFun∙ d b (coHomFun∙ d G.quotient x)
    augmented d x = C.compose d F.quotient E.map x ∙ cong (λ h → coHomFun∙ d h x) E.quotient-square ∙ sym (C.compose d b G.quotient x)
    operation : (k e : ℕ) (stable : e < suc k) (θ : Op.Operations e .fst) (x : coHomRed (suc k) ℤ/2 G.Cofiber) →
      map (suc k + e) .fst (Act.At.On.action k e stable θ G.Cofiber .fst x)
      ≡ Act.At.On.action k e stable θ F.Cofiber .fst (map (suc k) .fst x)
    operation k e stable θ x = sym (Act.At.natural k e stable θ E.map x)
    connecting : (d : ℕ) (x : coHomRed d ℤ/2 U) →
      map (suc d) .fst (Seq.Sequence.connecting g ℤ/2 d .fst x) ≡ Seq.Sequence.connecting f ℤ/2 d .fst (coHomFun∙ d a x)
    connecting d x = C.compose (suc d) E.map δg up
      ∙ cong (λ h → coHomFun∙ {G = ℤ/2} (suc d) h up) (Cof.connecting-natural∙ (f .fst) (g .fst) (a .fst) (b .fst) (λ x i → sq i .fst x))
      ∙ sym (C.compose (suc d) δf (suspFun∙ (a .fst)) up)
      ∙ cong (coHomFun∙ (suc d) δf) (Seq.Suspension.up-natural ℤ/2 d a x)
      where
      δf : F.Cofiber →∙ Susp∙ (typ A)
      δf = Cof.connecting∙ (f .fst)
      δg : G.Cofiber →∙ Susp∙ (typ U)
      δg = Cof.connecting∙ (g .fst)
      up : coHomRed (suc d) ℤ/2 (Susp∙ (typ U))
      up = Seq.Suspension.up ℤ/2 d {A = U} .fst x

module Pair {A B C U V W : Pointed₀} (f : A →∙ B) (g : B →∙ C) (p : U →∙ V) (q : V →∙ W)
  (a : A →∙ U) (b : B →∙ V) (c : C →∙ W)
  (lower : b ∘∙ f ≡ p ∘∙ a) (upper : c ∘∙ g ≡ q ∘∙ b) where
  module L = Arrow f p a b lower using (map; augmented; operation)
  module H = Arrow g q b c upper using (map; connecting; operation)
  private
    module F (d : ℕ) = Layer.Differential f g ℤ/2 d using (differential)
    module G (d : ℕ) = Layer.Differential p q ℤ/2 d using (differential)
  abstract
    chain : (d : ℕ) (x : coHomRed d ℤ/2 (Cof.PointedArrow.Cofiber p)) →
      H.map (suc d) .fst (G.differential d .fst x) ≡ F.differential d .fst (L.map d .fst x)
    chain d x = H.connecting d (coHomFun∙ d (Cof.PointedArrow.quotient p) x)
      ∙ cong (Seq.Sequence.connecting g ℤ/2 d .fst) (sym (L.augmented d x))
