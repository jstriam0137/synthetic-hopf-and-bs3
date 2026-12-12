{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesExplicitThree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int using (abs; pos)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import StemSeven.JamesInteger
open import StemSeven.JamesKernel using (killed; Lifts; attaching; forget)
open import StemSeven.JamesThirdCell using (DegreeThree)
import StemSeven.JamesLiftable as Lift
import StemSeven.JamesMixedCup as M
import StemSeven.JamesMixedDegree as Pair
import StemSeven.JamesEvaluation as Eval
import StemThree.MeasuredCyclicThree as Arithmetic

private
  module A = Arithmetic.Groups G U (π'Gr 11 (S₊∙ 5)) axis word degree u normalized

abstract
  -- This formula works for all lifts, including those given only
  -- as set-truncated classes with the stated projection.
  test : (x : Lifts) (h : M.Trivialization) (ext : M.Extension h) →
    abs (fst (Pair.pairing (fst ext)) (fst axis (fst x))) ≡ 3
  test (x , p) h ext = check x p
    where
    check : (v : fst G) → fst forget v ≡ attaching →
      abs (fst (Pair.pairing (fst ext)) (fst axis v)) ≡ 3
    check = ST.elim (λ _ → isSetΠ (λ _ → isProp→isSet (isSetℕ _ _))) λ f q →
      PT.rec (isSetℕ _ _) (λ r → Eval.attaching-degree-three f
        (λ s → cong (λ a → fst a s) r) h ext) (Iso.fun ST.PathIdTrunc₀Iso q)

  degree-three : DegreeThree
  degree-three = PT.rec2 PT.squash₁ choose Lift.third-lift M.relative-mixed-map
    where
    choose : Lifts → (Σ[ h ∈ M.Trivialization ] M.Extension h) → DegreeThree
    choose x (h , ext) = PT.map (λ { (k , null , eq) → k , eq , null })
      (A.Measured.three-coordinate (fst x) (killed x) (Pair.pairing (fst ext)) (test x h ext))
