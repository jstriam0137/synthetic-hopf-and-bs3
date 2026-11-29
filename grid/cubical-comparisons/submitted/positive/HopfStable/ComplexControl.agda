{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.ComplexControl where

-- Closed native-circle instance of the generator compatibility theorem.
-- The map is produced by the original uniform PositiveHopf consumer.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Literals
open import Cubical.Data.Fin.Literals
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.S1 using (base; _·_; rotIsEquiv)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Base
open import Cubical.Homotopy.Group.Base
import BrunerieDiagnostic.CircleControl as OriginalControl
import BrunerieDiagnostic.GroupSpecification as GroupSpecification
import HopfStable.ComplexGenerator as Generator

module Circle = Generator.Construction
  base _·_ (rotIsEquiv base) OriginalControl.right-translation-at-base

closed-uniform-suspended-hopf-is-one :
  equivFun (fst GroupSpecification.reproduced-pi4S3)
    Circle.uniform-suspended-hopf-class ≡ 1
closed-uniform-suspended-hopf-is-one =
  Circle.uniform-generator-under-reproduced-presentation

closed-uniform-suspended-hopf-is-nonzero :
  ¬ (Circle.uniform-suspended-hopf-class
      ≡ GroupStr.1g (snd (π'Gr 3 (S₊∙ 3))))
closed-uniform-suspended-hopf-is-nonzero =
  Circle.uniform-suspended-hopf-is-nonzero

closed-uniform-suspended-hopf-double-is-zero :
  GroupStr._·_ (snd (π'Gr 3 (S₊∙ 3)))
    Circle.uniform-suspended-hopf-class Circle.uniform-suspended-hopf-class
  ≡ GroupStr.1g (snd (π'Gr 3 (S₊∙ 3)))
closed-uniform-suspended-hopf-double-is-zero =
  Circle.uniform-suspended-hopf-double-is-zero
