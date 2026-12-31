{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveBinary where

-- The order-16 binary Hopf class has a lift of order 32.
-- Two corrected doubles from S¹³ and the last η-product complete
-- the four independent binary directions.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Nat.Properties using (znots)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using () renaming (C to Cyclic; _⊕_ to _⊞_)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import KernelLabels using (Reach)
open import HigherBinary using (module Stem18)
open import EighteenTwelveDouble using (A₁₂; A₁₃; E₁₁; E₁₂; H₁₂; module C; module J)
open import EighteenBinaryBounds using (c; twelve; bounded₁₂; module LowerSeventh)
open import EighteenRimCharts using (Lower; thirty-one-thirteen)
open import EighteenTwelveCoordinates public using (Model)
open import EighteenTwelveJoint using (joint; m; zero; cases)
import EighteenTwelveLast as Last
import EighteenTwelveEta as Eta
import EighteenTenBound
import BinaryReach
import CyclicKernelCoordinates as Coordinates
import DyadicSummand

Binary = Torsion.group A₁₂ (c 12) 32

private
  module L = LowerSeventh using (g; order)

  abstract
    gamma : Reach H₁₂ L.g
    gamma = BinaryReach.lift (c 12) H₁₂ 4 L.g L.order (EighteenTenBound.onto L.g) bounded₁₂

    large : ¬ Period 8 J.Z L.g
    large h = znots (sym (C.detect 120 (multiply J.Z C.generator 8 15 ∙ h)))

    descend : (a : fst A₁₃) →
      T.∥ Σ[ u ∈ fst A₁₂ ] isInKer H₁₂ u × (fst E₁₂ u ≡ pos 2 ℤ[ A₁₃ ]· a) ∥₁
    descend a = T.map (λ { (v , t) → fst E₁₁ v , J.suspends v , t }) (Eta.descend a)

  module With (e : GroupEquiv Lower A₁₃)
      (x : fst A₁₂) (h : fst H₁₂ x ≡ L.g) (k : ℕ) (p : Period (2 ^ k) A₁₂ x) where
    e' : GroupEquiv (Coordinates.K ⊞ Stem18.L) A₁₃
    e' = compGroupEquiv (DyadicSummand.associate {Cyclic 8} {Cyclic 8 ⊞ Cyclic 2} {Stem18.L}) e

    module Axis = Coordinates.At {A₁₂} {A₁₃} {J.Z} {Stem18.L}
      (c 12) (c 13) E₁₂ H₁₂ joint m zero cases descend Stem18.odd e'
      Last.r Last.w Last.two Last.last x k p
      (subst (Period 16 J.Z) (sym h) L.order)
      (λ t → large (subst (Period 8 J.Z) h t))

abstract
  chart : T.∥ GroupEquiv Model Binary ∥₁
  chart = T.rec2 T.squash₁ (λ { e (x , h , k , p) →
    With.Axis.chart e x h k p (twelve 5) }) thirty-one-thirteen gamma
