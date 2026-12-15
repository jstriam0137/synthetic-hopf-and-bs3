{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.Ninth where

-- The actual bracket <eta, 2, 8 sigma_2> at S^20 -> S^11.
-- Keep both nullhomotopies. MooreToda identifies the full coset.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition
  using (degree; pinchMultiple; pinchMultiple-class; source-degree; target-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.EtaPre as Pre
import HigherStems.EtaPrimary as Eta
import HigherStems.HopfPrimary as Hopf
import HigherStems.Toda as Toda

module Nine = Stem 9
module Eleven = Stem 11

left : S₊∙ 12 →∙ S₊∙ 11
left = Eta.η 8

middle : S₊∙ 12 →∙ S₊∙ 12
middle = degree 11 2

right-base : S₊∙ 18 →∙ S₊∙ 11
right-base = pinchMultiple 8 (Hopf.σ₂ 2)

-- Literal suspension permits the target-degree calculation below.
right : S₊∙ 19 →∙ S₊∙ 12
right = suspMap 17 right-base

module Bracket = Toda.Bracket left middle right

representative : Bracket.LeftNull → Bracket.RightNull → Nine.Representative 0
representative = Bracket.representative

Candidate : Type₀
Candidate = Bracket.Candidate

abstract
  left-zero : ST.∣ left ∘∙ middle ∣₂ ≡ ST.∣ const∙ (S₊∙ 12) (S₊∙ 11) ∣₂
  left-zero = source-degree 11 2 left ∙ Eta.two-η 8

-- Only the existing seventh-stem period is needed to inhabit this bracket.
module WithPeriod
  (seventh-period : pos 240 ℤ[ Hopf.Seven.G 0 ]· ST.∣ Hopf.σ 0 ∣₂
    ≡ GroupStr.1g (snd (Hopf.Seven.G 0))) where

  private
    abstract
      σ-period : pos 240 ℤ[ Hopf.Seven.G 2 ]· ST.∣ Hopf.σ 2 ∣₂
        ≡ GroupStr.1g (snd (Hopf.Seven.G 2))
      σ-period =
        cong (pos 240 ℤ[ Hopf.Seven.G 2 ]·_)
          (sym (Hopf.Seven.on-representative (Hopf.σ 0) 2))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom (Hopf.Seven.stabilize 2))
            ST.∣ Hopf.σ 0 ∣₂ (pos 240))
        ∙ cong (fst (fst (Hopf.Seven.stabilize 2))) seventh-period
        ∙ IsGroupHom.pres1 (snd (Hopf.Seven.stabilize 2))

      sixteen-σ₂ : pos 16 ℤ[ Hopf.Seven.G 2 ]· ST.∣ Hopf.σ₂ 2 ∣₂
        ≡ GroupStr.1g (snd (Hopf.Seven.G 2))
      sixteen-σ₂ = cong (pos 16 ℤ[ Hopf.Seven.G 2 ]·_) (Hopf.σ₂-class 2)
        ∙ sym (multiply (Hopf.Seven.G 2) ST.∣ Hopf.σ 2 ∣₂ 16 225)
        ∙ multiply (Hopf.Seven.G 2) ST.∣ Hopf.σ 2 ∣₂ 15 240
        ∙ cong (pos 15 ℤ[ Hopf.Seven.G 2 ]·_) σ-period
        ∙ rUnitℤ· (Hopf.Seven.G 2) (pos 15)

      twice-right-base : pos 2 ℤ[ Hopf.Seven.G 2 ]· ST.∣ right-base ∣₂
        ≡ GroupStr.1g (snd (Hopf.Seven.G 2))
      twice-right-base = cong (pos 2 ℤ[ Hopf.Seven.G 2 ]·_)
          (sym (pinchMultiple-class 17 8 (Hopf.σ₂ 2)))
        ∙ sym (multiply (Hopf.Seven.G 2) ST.∣ Hopf.σ₂ 2 ∣₂ 2 8)
        ∙ sixteen-σ₂

  abstract
    right-zero : ST.∣ middle ∘∙ right ∣₂ ≡ ST.∣ const∙ (S₊∙ 19) (S₊∙ 12) ∣₂
    right-zero = target-degree right-base 2
      ∙ sym (homPresℤ· (suspMapπ'Hom 17) ST.∣ right-base ∣₂ (pos 2))
      ∙ cong (fst (suspMapπ'Hom 17)) twice-right-base
      ∙ IsGroupHom.pres1 (snd (suspMapπ'Hom 17))

    exists : PT.∥ Candidate ∥₁
    exists = Bracket.from-null-classes left-zero right-zero

-- An actual eta^2 product in stem 11: suspend the ninth-stem map four
-- times, then postcompose by the two marked Hopf maps S^15 -> S^13.
-- No comparison with four times an eleventh-stem Toda candidate is asserted.
η² : S₊∙ 15 →∙ S₊∙ 13
η² = Eta.η 10 ∘∙ Eta.η 11

η²-postcompose : Nine.Representative 0 → Eleven.Representative 0
η²-postcompose f = η² ∘∙ Nine.suspend f 4

candidate-product : Candidate → fst (Eleven.G 0)
candidate-product c = ST.map η²-postcompose (fst c)

candidate-product-representative : (p : Bracket.LeftNull) (q : Bracket.RightNull) →
  candidate-product (Bracket.from-choices (p , q))
    ≡ ST.∣ η²-postcompose (representative p q) ∣₂
candidate-product-representative p q = refl

private
  abstract
    twice-η² : pos 2 ℤ[ π'Gr 14 (S₊∙ 13) ]· ST.∣ η² ∣₂
      ≡ GroupStr.1g (snd (π'Gr 14 (S₊∙ 13)))
    twice-η² = sym (homPresℤ· pre ST.∣ Eta.η 10 ∣₂ (pos 2))
      ∙ cong (fst pre) (Eta.two-η 10) ∙ IsGroupHom.pres1 (snd pre)
      where
      pre : GroupHom (π'Gr 13 (S₊∙ 13)) (π'Gr 14 (S₊∙ 13))
      pre = Pre.With.At.by (Eta.η 10) (S₊∙ 13)

abstract
  twice-product-representative : (f : Nine.Representative 0) →
    pos 2 ℤ[ Eleven.G 0 ]· ST.∣ η²-postcompose f ∣₂
      ≡ GroupStr.1g (snd (Eleven.G 0))
  twice-product-representative f = sym (homPresℤ· pre ST.∣ η² ∣₂ (pos 2))
    ∙ cong (fst pre) twice-η² ∙ IsGroupHom.pres1 (snd pre)
    where
    pre : GroupHom (π'Gr 14 (S₊∙ 13)) (Eleven.G 0)
    pre = Pre.With.At.by (Nine.suspend f 3) (S₊∙ 13)

  twice-candidate-product : (c : Candidate) →
    pos 2 ℤ[ Eleven.G 0 ]· candidate-product c
      ≡ GroupStr.1g (snd (Eleven.G 0))
  twice-candidate-product c =
    ST.elim
      {B = λ x → pos 2 ℤ[ Eleven.G 0 ]· ST.map η²-postcompose x
        ≡ GroupStr.1g (snd (Eleven.G 0))}
      (λ _ → ST.isSetPathImplicit) twice-product-representative (fst c)
