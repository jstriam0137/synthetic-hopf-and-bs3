{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenIntegral where

-- Assemble π₁₄(S³) from its subgroup killed by eight and its odd marks.
-- The quaternionic Hopf splitting transports the chart to π₁₅(S⁴).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.CoprimeSplit using (product; module On)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import BinaryExponent using (commute)
open import KleinKernel using (Klein)
open import ElevenThreePrimary using (Root; roots; low)
open import UnstableClient using (quaternionic)
import EighthClassification as Eight
import FiveLow
import ElevenPrimary
import ThreeOnThree
import ThirdExponent
import SevenPrimary

G = π'Gr 13 (S₊∙ 3)
H = π'Gr 14 (S₊∙ 4)
module K = On G (π'-comm 12 {A = S₊∙ 3})

private
  module P = ElevenPrimary.Strip G (π'-comm 12 {A = S₊∙ 3})
  module Odd = K.Split 3 7 (inverse 3 7 1 2 refl)
  module All = K.Split 8 21 (inverse 8 21 5 13 refl)

  -- The strip has multiplier 448 · 64 = 7 · 2¹².
  abstract
    power : (x : fst G) → Period 4096 G (pos 21 ℤ[ G ]· x)
    power x = multiply G (pos 21 ℤ[ G ]· x) 64 64
      ∙ cong (pos 64 ℤ[ G ]·_) (commute G 64 21 x ∙ multiply G y 3 7)
      ∙ commute G 64 3 (pos 7 ℤ[ G ]· y)
      ∙ cong (pos 3 ℤ[ G ]·_) (sym (multiply G y 64 7))
      ∙ ThreeOnThree.period (fst P.clean x) (P.strip x (FiveLow.bound x))
      where
      y : fst G
      y = pos 64 ℤ[ G ]· x

abstract
  period : (x : fst G) → Period 168 G x
  period x = multiply G x 8 21 ∙ ThirdExponent.eight 12 (pos 21 ℤ[ G ]· x) (power x)

Binary = DirProd (ℤGroup/ 4) Klein
AtTwo = GroupEquiv Binary (K.L.group 8)
OddFactors = DirProd (ℤGroup/ 3) (ℤGroup/ 7)
Three = DirProd Binary OddFactors
Four = DirProd Eight.Cube Three

odd : Root → GroupEquiv OddFactors (K.L.group 21)
odd w = compGroupEquiv (product (low w) SevenPrimary.Three.chart) Odd.equivalence

three : AtTwo → Root → GroupEquiv Three G
three e w = compGroupEquiv (product e (odd w))
  (compGroupEquiv All.equivalence (K.full 168 period))

four : AtTwo → Root → GroupEquiv Four H
four e w = compGroupEquiv (product Eight.fifteen-seven (three e w)) (quaternionic 13)

on-three : T.∥ AtTwo ∥₁ → T.∥ GroupEquiv Three G ∥₁
on-three = T.rec T.squash₁ (λ e → T.map (three e) roots)

on-four : T.∥ AtTwo ∥₁ → T.∥ GroupEquiv Four H ∥₁
on-four = T.rec T.squash₁ (λ e → T.map (four e) roots)
