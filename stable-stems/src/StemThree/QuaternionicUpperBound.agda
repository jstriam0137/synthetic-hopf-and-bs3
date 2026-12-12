{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.QuaternionicUpperBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import StemThree.JamesExponent using (Exponent; six-three-exponent)
import QuaternionicGeneration as Reduction
import QuaternionicBoundaryStable as Calibration

module Construction (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
  (l : isEquiv (raw e)) (r : isEquiv (λ x → raw x e)) where
  module Actual = Reduction.Construction e raw l r
  module Q = Actual.Q
  private
    module C = Calibration.Construction e raw l r
    F = π'Gr 5 Q.LES.fib
    S = π'Gr 5 (S₊∙ 3)

  fibre-twelve : Exponent 12 F
  fibre-twelve b = PT.rec (ST.squash₂ _ _) kill (Q.fibre-groups-merely-spherical 5)
    where
    kill : GroupEquiv F S → pos 12 ℤ[ F ]· b ≡ 1π' 6
    kill chart = sym (retEq (fst chart) _) ∙ cong (invEq (fst chart))
      (homPresℤ· hom b (pos 12) ∙ six-three-exponent (fst hom b)
        ∙ sym (IsGroupHom.pres1 (snd hom))) ∙ retEq (fst chart) _
      where hom = GroupEquiv→GroupHom chart

  twenty-four-suspension-zero : C.StableZero
  twenty-four-suspension-zero = C.boundary→stable
    (fibre-twelve (fst Q.connecting7 Actual.W.square))
