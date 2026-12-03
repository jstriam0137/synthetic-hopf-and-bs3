{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedCofiberLayerChain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.LoopedCofiberConnectingHom as Hom
import HopfInvariantOne.Geometry.LoopedCofiberAugmentation as Aug
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as Map
import HopfInvariantOne.Geometry.IteratedCounitCohomologyNaturality as N
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as C
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Fun
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo

module At {A B C₀ U V W : Pointed₀} (f : A →∙ B) (g : B →∙ C₀) (p : U →∙ V) (q : V →∙ W) (r : ℕ)
  (a : A →∙ (Ω^ r) U) (b : B →∙ (Ω^ r) V) (c : C₀ →∙ (Ω^ r) W)
  (lower : Ω^→ r p ∘∙ a ≡ b ∘∙ f) (upper : Ω^→ r q ∘∙ b ≡ c ∘∙ g) (d : ℕ) where
  private
    module F = Map.Square f p r a b lower using (pull)
    module G = Map.Square g q r b c upper using (pull)
    module H = Hom.At g q r b c upper d using (domain-pull; connecting)
    module L₀ = Aug.At f p r a b lower using (base-map; augmented; codomain)
    module T = Map.Target p r using (codomain-back; codomain-agrees)
    module X = Geo.Differential f g ℤ/2 d using (differential)
    module Y = Geo.Differential p q ℤ/2 (r + d) using (differential)
    eps = L.iterated-counit r V
    Z = L.loopObject r V
    beta = T.codomain-back ∘∙ b
    agrees : (u : coHomRed (r + d) ℤ/2 V) → H.domain-pull u ≡ L₀.base-map d .fst u
    agrees u = cong (λ h → coHomFun∙ d (h ∘∙ b) (Map.desuspend r d Z .fst y)) (sym T.codomain-agrees)
      ∙ N.down-natural r d beta y
      ∙ cong (Map.desuspend r d B .fst) (Fun.Functor.compose ℤ/2 (r + d) (L.suspendArrow r beta) eps u)
      where
      y : coHomRed (r + d) ℤ/2 (L.suspendObject r Z)
      y = coHomFun∙ (r + d) eps u
  abstract
    chain : (u : coHomRed (r + d) ℤ/2 (Cone.PointedArrow.Cofiber p)) →
      G.pull (suc d) .fst (subst (λ j → coHomRed j ℤ/2 (Cone.PointedArrow.Cofiber q)) (sym (+-suc r d)) (Y.differential .fst u))
      ≡ X.differential .fst (F.pull d .fst u)
    chain u = H.connecting v ∙ cong (C.Sequence.connecting g ℤ/2 d .fst) (agrees v ∙ sym (L₀.augmented d u))
      where
      v : coHomRed (r + d) ℤ/2 V
      v = coHomFun∙ (r + d) (Cone.PointedArrow.quotient p) u
