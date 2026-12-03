{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalQuotientBarForm where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.EvaluationBilinearity as Linear
import HopfInvariantOne.Geometry.EvaluationOperations as Op
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Continuation.PairingGradeTransport as Grade

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (k : ℕ) where
  private
    Z = PointedArrow.Cofiber g
    ε = PointedArrow.quotient g
    H : ℕ → Type₀
    H i = coHomRed (2 + i) ℤ/2 Z
    X : ℕ → Type₀
    X i = πAb i C .fst
    pairing : (i : ℕ) → H i → X i → ℤ/2 .fst
    pairing i u x = Ev.Evaluation.evaluate ℤ/2 i u .fst (πAbMap i ε .fst x)
    module P = Grade.At H X (ℤ/2 .fst) pairing
    module D = Geo.Differential f g ℤ/2 (suc k)
    module V = Ev.Evaluation ℤ/2 k
  module Along (m : ℕ) (e : k ≡ m) (x : X m) where
    private
      x′ : X k
      x′ = subst X (sym e) x
      z : πAb k Z .fst
      z = πAbMap k ε .fst x′
    form : Full.Forms.G Z (2 + k) .fst
    form .fst = Linear.Pairing.evaluate-cohom-hom k z
    form .snd = funExt λ { (d , ne , op , u) → Op.Evaluation.different-degree-operation-zero k d ne op u z }
    abstract
      reads : (v : H k) → form .fst .fst v ≡ pairing m (subst H e v) x
      reads v = sym (P.natural e v x)
      incoming : (t : coHomRed (suc k) ℤ/2 (PointedArrow.Cofiber f)) →
        form .fst .fst (D.differential .fst t) ≡ fzero
      incoming t = sym (cong (λ h → h .fst x′) (V.evaluate-natural ε v))
        ∙ cong (λ u → V.evaluate u .fst x′) (D.augmentation-zero t) ∙ Linear.Pairing.evaluation-zero k x′
        where
        v : H k
        v = D.differential .fst t
