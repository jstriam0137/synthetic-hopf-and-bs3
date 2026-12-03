{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.UniversalOrdinarySquareRead where

-- Evaluation of reduced universal operations on any ordinary input class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomRed; coHomRedGr; coHomHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Sq
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red

open Gr.SquareGroups
open Gr.SquareMap
module On (X : Type₀) where
  module C = Cartan.Construction X using (SqH⁺; SqH⁺-hom)
  ordinary : Gr.SquareGroups
  ordinary .groups d = coHomGr d ℤ/2 X
  ordinary .squares = C.SqH⁺-hom

  module At (n : ℕ) where
    K = EM∙ ℤ/2 n
    fund : coHomRed n ℤ/2 K
    fund = ST.∣ idfun∙ K ∣₂
    eval : (v : coHom n ℤ/2 X) (d : ℕ) → AbGroupHom (coHomRedGr d ℤ/2 K) (ordinary .groups d)
    eval v d = ST.rec isSetGroupHom (λ f → compGroupHom (Red.At.forget-hom K d) (coHomHom {G = ℤ/2} d f)) v
    private
      natural : (v : coHom n ℤ/2 X) (d i : ℕ) (x : coHomRed d ℤ/2 K) →
        eval v (d + i) .fst (Sq.CohomologySquares K .squares d i .fst x) ≡ C.SqH⁺ d i (eval v d .fst x)
      natural = ST.elim (λ _ → isSetΠ λ _ → isSetΠ λ _ → isSetΠ λ _ → ST.isSetPathImplicit) λ f d i →
        ST.elim (λ _ → ST.isSetPathImplicit) λ h → refl
    map : (v : coHom n ℤ/2 X) → Gr.SquareMap (Sq.CohomologySquares K) ordinary
    map v .component = eval v
    map v .commutes = natural v
    fundamental : (v : coHom n ℤ/2 X) → eval v n .fst fund ≡ v
    fundamental = ST.elim (λ _ → ST.isSetPathImplicit) λ f → refl
