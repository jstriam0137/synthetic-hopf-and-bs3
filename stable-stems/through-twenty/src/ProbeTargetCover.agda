{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeTargetCover where

-- The two high coordinates and the reduction of the integral
-- coordinate suffice for all tests on the equation space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import TowerProbeEquations using (target; module I)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import StablePrimitiveClass as Primitive

W = Product∙ (K 64) (K 64)
l : target →∙ I.Z
l = fst , refl
e : target →∙ W
e = snd , refl
h : target →∙ K 55
h = I.s ∘∙ l
g : target →∙ K 64
g = _∘∙_ {B = W} (fst , refl) e
t : target →∙ K 64
t = _∘∙_ {B = W} (snd , refl) e

abstract
  connected : isConnected 56 (typ target)
  connected = connected-sigma {A = typ I.Z} {B = λ _ → typ W} 56 (isConnectedKn 54)
    (λ _ → connected-sigma {A = typ (K 64)} {B = λ _ → typ (K 64)} 56
      (isConnectedSubtr 56 9 (isConnectedEM 64)) (λ _ → isConnectedSubtr 56 9 (isConnectedEM 64)))

module Degree (d : ℕ) (bound : 2 + d ≤ 110) where
  private
    c : isConnected 56 (typ (K 64))
    c = isConnectedSubtr 56 9 (isConnectedEM 64)
    module U = Primitive.Split ℤ/2 d 54 54 {I.Z} {W} (isConnectedKn 54)
      (connected-sigma {A = typ (K 64)} {B = λ _ → typ (K 64)} 56 c (λ _ → c)) bound
      using (combine; l; r)
    module V = Primitive.Split ℤ/2 d 54 54 {K 64} {K 64} c c bound using (combine; l; p; q; r)
    module F = Exact.Functor ℤ/2 d using (compose)
  module A = AbGroupStr (snd (H target d))

  Reduction = isSurjective (coHomHom∙ {G = ℤ/2} d I.s)
  module Test (P : fst (H target d) → Type₀) (prop : (x : fst (H target d)) → isProp (P x))
      (plus : (x y : fst (H target d)) → P x → P y → P (x A.+ y)) where
    abstract
      all : Reduction → ((x : fst (H (K 55) d)) → P (coHomFun∙ d h x)) →
        ((x : fst (H (K 64) d)) → P (coHomFun∙ d g x)) →
        ((x : fst (H (K 64) d)) → P (coHomFun∙ d t x)) → (x : fst (H target d)) → P x
      all red u v w x = subst P (sym (U.combine x _ _ refl refl)) (plus _ _ left right)
        where
        a : fst (H I.Z d)
        a = coHomFun∙ d U.l x
        b : fst (H W d)
        b = coHomFun∙ d U.r x
        left : P (coHomFun∙ d l a)
        left = T.rec (prop _) (λ { (z , p) →
          subst P (sym (F.compose l I.s z) ∙ cong (coHomFun∙ d l) p) (u z) }) (red a)
        right : P (coHomFun∙ d e b)
        right = subst P (sym (cong (coHomFun∙ d e) (V.combine b _ _ refl refl)
          ∙ pres· (snd (coHomHom∙ d e)) _ _
          ∙ cong₂ A._+_ (F.compose e V.p _) (F.compose e V.q _)))
          (plus _ _ (v (coHomFun∙ d V.l b)) (w (coHomFun∙ d V.r b)))
