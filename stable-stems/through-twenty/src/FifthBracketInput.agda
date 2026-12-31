{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthBracketInput where

-- Use the exponent of the eighth stem to put the right-hand map
-- in the kernel of postcomposition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import EighthClassification using (C₂; Klein; eighth-stem)
open import HigherStems.HopfPrimary using (σ₂)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open import HigherStems.SuspendedDegree using (suspended-degree-class)
open import HopfLiftDesuspension using (suspend-composite-at)
import NinthStemCandidate as N
import MooreBracketPeriod as M
open IsGroupHom
open ST using (∣_∣₂)

private
  H = Stem.G 8 1
  e = eighth-stem 1
  module Bit = Chart 1 C₂ idGroupEquiv
  E = Stem.step 7 2
  d = degree 10 2
  z = d ∘∙ N.right-base
  post = π'∘∙Hom 18 M.η
  u = GroupEquiv→GroupHom E

  abstract
    plane : (v : fst Klein) → Period 2 Klein v
    plane (i , j) = ΣPathP (Bit.period i , Bit.period j)

    two : (x : fst H) → Period 2 H x
    two x = subst (Period 2 H) (secEq (fst e) x)
      (send {n = 2} (GroupEquiv→GroupHom e) _ (plane (invEq (fst e) x)))

    raised : fst (fst E) ∣ z ∣₂ ≡ 1π' 19
    raised = cong ∣_∣₂ (suspend-composite-at 10 17 d N.right-base)
      ∙ cong (ST.map (_∘∙ N.right)) (suspended-degree-class 10 2)
      ∙ N.right-zero

abstract
  right : ∣ d ∘∙ N.right-base ∣₂ ≡ 1π' 18
  right = sym (retEq (fst E) ∣ z ∣₂)
    ∙ cong (invEq (fst E)) (raised ∙ sym (pres1 (snd E)))
    ∙ retEq (fst E) (1π' 18)

  test : isInKer post ∣ N.right ∣₂
  test = cong (fst post) (cong (fst u) (sym (pinchMultiple-class 17 8 (σ₂ 2)))
      ∙ homPresℤ· u ∣ σ₂ 2 ∣₂ (pos 8))
    ∙ homPresℤ· post (fst u ∣ σ₂ 2 ∣₂) (pos 8)
    ∙ multiply H (fst post (fst u ∣ σ₂ 2 ∣₂)) 4 2
    ∙ cong (pos 4 ℤ[ H ]·_) (two _) ∙ rUnitℤ· H (pos 4)
