{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangCriterion where

-- The remaining question about this particular Toda value is one
-- equality test on the seventh sphere stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import MarkedSeventh using (seventh-stem)
open import HigherStems.HopfPrimary using (module Seven)
open import MooreEta using (G; mark)
open import MooreMiddleCell using (middle)
open import MooreMiddleImage using (values)
open import MooreToda using (module Projection)
open import ChosenCharts using (All)
open import ChangValue using (selected)
import OneChoice
open IsGroupHom

projection : fst G
projection = fst middle selected

Survives = ¬ isInKer middle selected

private
  chart = compGroupEquiv (seventh-stem 2) (compGroupEquiv (Seven.step 2) (Seven.step 3))
  e = fst chart
  abstract
    nonzero : ¬ (mark ≡ GroupStr.1g (snd G))
    nonzero h = snotz (cong fst (sym (retEq e (120 , tt)) ∙
      cong (invEq e) (Projection.at-half ∙ h ∙ sym (pres1 (snd chart))) ∙ retEq e (0 , tt)))

test : Dec Survives
test = Sum.rec (λ p → no (λ f → f p)) (λ q → yes (λ p → nonzero (sym q ∙ p))) (values selected)

abstract
  marked : Survives → projection ≡ mark
  marked h = Sum.rec (λ p → Empty.rec (h p)) (λ p → p) (values selected)

complete : Survives → All
complete h = OneChoice.from-middle (selected , marked h)
