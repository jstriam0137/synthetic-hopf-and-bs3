{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FixedStageCofiberBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Q
import HopfInvariantOne.Geometry.CofiberCohomologyExact as E
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Delta

module At {A B X Y : Pointed₀} (f : A →∙ X) (g : B →∙ X) (h : X →∙ Y) (a : A →∙ B) (e : idfun∙ X ∘∙ f ≡ g ∘∙ a) where
  module C = Q.Construction f g a (idfun∙ X) e using (map)
  private module F = PointedArrow f using (quotient)
  private module G = PointedArrow g using (quotient; Cofiber)
  point : (d : ℕ) (z : coHomRed d ℤ/2 G.Cofiber) →
    Delta.Differential.differential f h ℤ/2 d .fst (coHomFun∙ d C.map z) ≡ Delta.Differential.differential g h ℤ/2 d .fst z
  point d z = cong (LES.Sequence.connecting h ℤ/2 d .fst)
    (E.Functor.compose ℤ/2 d F.quotient C.map z ∙ E.Functor.homotopy ℤ/2 d (C.map ∘∙ F.quotient) G.quotient (λ _ → refl) z)
