{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenLoopOmega where

-- Start with the marked second axis of π₂₄(S¹²). In the loop
-- coordinates of the James stage it is an involution over η₂₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StableStems.ClassicalLow using (first-at-one)
open import StableStems.Vanishing using (fifth-stem)
open import LowProducts using (η)
open import ThreeByThree using (Period)
import TwelfthUpperCharts
import TwelfthStable
import JamesLoopChart
import JamesInvariant
open IsGroupHom

module Early = JamesLoopChart.At 9 20 (8 , refl) (7 , refl)
module Late = JamesLoopChart.At 9 27 (1 , refl) (0 , refl)
module Middle = JamesInvariant.James 9 24 (4 , refl) (3 , refl)
module U = TwelfthUpperCharts.At TwelfthStable.nonzero
module M = Early.M
open Early public using (X; b)
abstract
  f : fst (π'Gr 21 X)
  f = fst (fst Early.under) U.second-generator

  computes : f ≡ fst (fst Early.under) U.second-generator
  computes = refl
Y = M.Q.fib
r = M.rim
e = Late.J.rim-equiv

abstract
  connected : isConnected 3 (typ X)
  connected = isConnectedPath 3 (isConnectedFun→isConnected 4
    (isConnectedComp (λ _ → tt) (fst M.read) 4
      (isConnected→isConnectedFun 4 (isConnectedSubtr 4 8 (isConnectedPath 12 (sphereConnected 12) _ _)))
      (isConnectedFunSubtr 4 29 _ M.read-connected))) _ _

  small : isContr (fst (π'Gr 25 Y))
  small = isOfHLevelRespectEquiv 0 (fst Middle.rim-equiv) (fifth-stem 14)

  twice : Period 2 (π'Gr 21 X) f
  twice = sym (homPresℤ· (GroupEquiv→GroupHom Early.under) U.second-generator (pos 2))
    ∙ cong (fst (fst Early.under)) (U.exponent U.second-generator) ∙ pres1 (snd Early.under)

  image : fst Early.post f ≡ ∣ r ∘∙ η 18 ∣₂
  image = Early.value U.second-generator ∙ cong (fst Early.J.post) (U.second-james ∙ first-at-one 18)
