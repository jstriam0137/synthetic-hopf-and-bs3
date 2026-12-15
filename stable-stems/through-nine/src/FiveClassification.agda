{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveClassification where

-- The suspension itself is a group equivalence. Given a low Moore
-- representative it carries all three marked coordinates to S⁵.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isInjective; GroupEquiv; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; isPropIsInjective; compGroupEquiv)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import MuClassification using (C₂; K; Candidate; with-representative; exists; module Charts)
open MuClassification.Five public using (A₄; A₅; E₄; onto; exponent)
import FiveComparison
import FiveCoextension
import FiveFibre
import FiveJames

private
  module With (h : FiveFibre.James) (p : FiveFibre.Agreement h) where
    module C = FiveComparison.On h p
    abstract
      mono : isInjective E₄
      mono = FiveFibre.On.injective h p C.comparison (C.onto (FiveCoextension.On.onto C.stage C.agreement))

abstract
  injective : isInjective E₄
  injective = T.rec (isPropIsInjective E₄) (λ { (h , p) → With.mono h p }) FiveJames.extension

suspension : GroupEquiv A₄ A₅
suspension = BijectionIsoToGroupEquiv (bijIso E₄ injective onto)

P = DirProd C₂ K

at-four : Candidate → GroupEquiv P A₄
at-four c = Charts.thirteen-four (fst (with-representative c))

at-five : Candidate → GroupEquiv P A₅
at-five c = compGroupEquiv (at-four c) suspension

coordinates : (c : Candidate) (x : fst P) →
  fst (fst (at-five c)) x ≡ fst E₄ (fst (fst (at-four c)) x)
coordinates c x = refl

abstract
  fourteen-five : T.∥ GroupEquiv P A₅ ∥₁
  fourteen-five = T.map at-five exists
