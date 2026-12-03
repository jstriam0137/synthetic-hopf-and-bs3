{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableReducedOperationAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHom; coHomFun; coHomFun∙; coHom≅coHomRed)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.StableCohomologyPrimitives as Primitive
import HopfInvariantOne.Geometry.RepresentedCohomologyOperations as Rep
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Algebra

module Positive (k : ℕ) (X : Pointed₀) where
  reduce = coHom≅coHomRed k ℤ/2 X
  forget = invEq (reduce .fst)
  reflect : (x y : coHomRed (suc k) ℤ/2 X) → forget x ≡ forget y → x ≡ y
  reflect x y p = sym (secEq (reduce .fst) x) ∙ cong (reduce .fst .fst) p ∙ secEq (reduce .fst) y

forget-pull : (k : ℕ) {X Y : Pointed₀} (f : X →∙ Y) (x : coHomRed (suc k) ℤ/2 Y) →
  Positive.forget k X (coHomFun∙ (suc k) f x) ≡ coHomFun (suc k) (f .fst) (Positive.forget k Y x)
forget-pull k f = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

module At (k e : ℕ) (w : e < suc k) (b : Algebra.Operations e .fst) where
  private module P = Primitive.At k e w using (action; module S)
  representative = P.S.equivalence .fst .fst b
  ordinary = Rep.At.realize (suc k) (suc k + e) representative
  module On (X : Pointed₀) where
    private
      module I = Positive k X using (reduce; forget)
      module O = Positive (k + e) X using (reduce; forget)
    action : AbGroupHom (coHomRedGr (suc k) ℤ/2 X) (coHomRedGr (suc k + e) ℤ/2 X)
    action = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv I.reduce))
      (compGroupHom (P.action (typ X) representative) (GroupEquiv→GroupHom O.reduce))
    computes : (x : coHomRed (suc k) ℤ/2 X) →
      O.forget (action .fst x) ≡ ordinary .fst (typ X) (I.forget x)
    computes x = retEq (O.reduce .fst) _
  abstract
    natural : {X Y : Pointed₀} (f : X →∙ Y) (x : coHomRed (suc k) ℤ/2 Y) →
      On.action X .fst (coHomFun∙ (suc k) f x) ≡ coHomFun∙ (suc k + e) f (On.action Y .fst x)
    natural {X} {Y} f x = Positive.reflect (k + e) X _ _
      (On.computes X _ ∙ cong (ordinary .fst (typ X)) (forget-pull k f x)
      ∙ ordinary .snd (typ X) (typ Y) (f .fst) (Positive.forget k Y x)
      ∙ cong (coHomFun (suc k + e) (f .fst)) (sym (On.computes Y x))
      ∙ sym (forget-pull (k + e) f (On.action Y .fst x)))
