{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree76CoordinateRepresentation where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Fun

module At {C P V : Pointed₀} (ev : C →∙ P) (read : P →∙ V) (insert : V →∙ P)
  (sec : (v : coHomRed 76 ℤ/2 P) → coHomFun∙ 76 read (coHomFun∙ 76 insert v) ≡ v) where
  private module F = Fun.Functor ℤ/2 76
  abstract
    represents : (e : coHomRed 76 ℤ/2 P ≃ coHomRed 76 ℤ/2 C)
      → ((v : coHomRed 76 ℤ/2 P) → e .fst v ≡ coHomFun∙ 76 ev v)
      → (x : coHomRed 76 ℤ/2 C) → Σ[ z ∈ coHomRed 76 ℤ/2 V ] coHomFun∙ 76 (read ∘∙ ev) z ≡ x
    represents e agrees x = let v = invEq e x in coHomFun∙ 76 insert v ,
      sym (F.compose ev read (coHomFun∙ 76 insert v)) ∙ cong (coHomFun∙ 76 ev) (sec v)
      ∙ sym (agrees v) ∙ secEq e x
