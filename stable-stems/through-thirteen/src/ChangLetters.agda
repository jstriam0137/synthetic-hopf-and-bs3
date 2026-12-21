{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangLetters where

-- α has coordinates (-6ν,η²) and β has coordinates (0,6ν).
-- Defining homotopies disappear because the two projections jointly
-- detect both classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (target-degree; pinchMultiple; pinchMultiple-class)
open import LowProducts using (η; ν; η³≡12ν)
open import MuProduct using (module Triple)
open import HopfLiftDesuspension using (suspend-composite-at)
open import NinthStemCandidate using (middle)
open import MooreEtaCell using (η₁₂)
open import ChangPair using (module At)
import ChangDetection as D
import ChangLift as L
open IsGroupHom

module Four = At 14
module Five = At 15

private
  module A = GroupStr (snd Four.B)
  module B = GroupStr (snd Five.B)
  Z = π'Gr 14 (S₊∙ 12)
  module Cube = Triple 4 5 6 7 (η 2) (η 3) (η 4) (ν 0) (pos 12)
    (cong ∣_∣₂ (∘∙-assoc (η 2) (η 3) (η 4)) ∙ η³≡12ν)


  h : fst L.Four.H
  h = ∣ η 10 ∘∙ η 11 ∣₂
  g : fst L.Four.G
  g = pos 6 ℤ[ Z ]· ∣ ν 7 ∣₂
  j : fst L.Five.H
  j = pos 6 ℤ[ L.Five.H ]· ∣ ν 8 ∣₂
  o : fst L.Five.G
  o = 1π' 16

  abstract
    cube : fst L.Four.t h ≡ pos 12 ℤ[ Z ]· ∣ ν 7 ∣₂
    cube = cong ∣_∣₂ (sym (∘∙-assoc (η 9) (η 10) (η 11))) ∙ Cube.suspend 7

    relation : fst L.Four.t h ≡ fst L.Four.d g
    relation = cube ∙ multiply Z ∣ ν 7 ∣₂ 6 2
      ∙ cong (pos 6 ℤ[ Z ]·_) (sym (target-degree (ν 6) 2))
      ∙ sym (homPresℤ· L.Four.d ∣ ν 7 ∣₂ (pos 6))

    null : fst L.Five.t j ≡ fst L.Five.d o
    null = isContr→isProp (fourth-stem 6) _ _

  a : L.Four.Output h g
  a = L.A.choose h g relation
  b : L.Five.Output j o
  b = L.B.choose j o null

α : fst Four.A
α = fst a

β : fst Five.A
β = fst b

abstract
  α-mid : fst Four.mid α ≡ A.inv (pos 6 ℤ[ Four.B ]· ∣ ν 8 ∣₂)
  α-mid = fst (snd a) ∙ cong A.inv (homPresℤ· L.Four.project₁ ∣ ν 7 ∣₂ (pos 6))

  α-top : fst Four.top α ≡ ∣ η 11 ∘∙ η 12 ∣₂
  α-top = snd (snd a) ∙ cong ∣_∣₂ (suspend-composite-at 13 14 (η 10) (η 11))

  β-mid : fst Five.mid β ≡ B.1g
  β-mid = isContr→isProp (fourth-stem 7) _ _

  β-top : fst Five.top β ≡ pos 6 ℤ[ Five.C ]· ∣ ν 9 ∣₂
  β-top = snd (snd b) ∙ homPresℤ· L.Five.project₂ ∣ ν 8 ∣₂ (pos 6)
