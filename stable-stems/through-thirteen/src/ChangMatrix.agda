{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangMatrix where

-- The two columns of the middle matrix (4,-η;0,2) give
-- 4α = 0 and αη = 2β. Its two rows annihilate (3ν,η²).
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import LowProducts using (η; ν; η³≡12ν)
open import MuProduct using (module Triple; module Right)
open import MooreEtaCell using (Y)
open import MooreMiddleCell using (collapse)
open import ChangPair using (module Upper)
open import ChangLetters
import ChangBottom
import ChangDetection as D
open IsGroupHom

post = Right.by-η Y 13
p = Right.by-η (S₊∙ 14) 13

private
  module A = GroupStr (snd Four.B)
  module B = GroupStr (snd Five.B)
  module H = GroupStr (snd Five.A)
  module S = Torsion Four.B (π'-comm 14 {A = S₊∙ 13}) 4
  module Cube = Triple 4 5 6 7 (η 2) (η 3) (η 4) (ν 0) (pos 12)
    (cong ∣_∣₂ (∘∙-assoc (η 2) (η 3) (η 4)) ∙ η³≡12ν)

  abstract
    commute : (v : fst Four.A) → fst Five.top (fst post v) ≡ fst p (fst Four.top v)
    commute = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (sym (∘∙-assoc Upper.project g (η 13)))

    left : isInKer Four.mid (pos 4 ℤ[ Four.A ]· α)
    left = homPresℤ· Four.mid α (pos 4) ∙ cong (fst S.scale) α-mid
      ∙ presinv (snd S.scale) (pos 6 ℤ[ Four.B ]· ∣ ν 8 ∣₂)
      ∙ cong A.inv (sym (multiply Four.B ∣ ν 8 ∣₂ 4 6)
        ∙ Chart.period 23 Four.B (third-stem 8) ∣ ν 8 ∣₂)
      ∙ GroupTheory.inv1g Four.B

    right : isInKer Four.top (pos 4 ℤ[ Four.A ]· α)
    right = homPresℤ· Four.top α (pos 4) ∙ cong (pos 4 ℤ[ Four.C ]·_) α-top
      ∙ multiply Four.C ∣ η 11 ∘∙ η 12 ∣₂ 2 2
      ∙ cong (pos 2 ℤ[ Four.C ]·_) (Right.twice (S₊∙ 14) 12 ∣ η 11 ∣₂)
      ∙ rUnitℤ· Four.C (pos 2)

abstract
  first-column : pos 4 ℤ[ Four.A ]· α ≡ 1π' 16
  first-column = D.Four.kernel _ left right

  second-column : fst post α ≡ pos 2 ℤ[ Five.A ]· β
  second-column = D.Five.joint (fst post α) (pos 2 ℤ[ Five.A ]· β)
    (isContr→isProp (fourth-stem 7) _ _)
    (commute α ∙ cong (fst p) α-top ∙ Cube.suspend 9 ∙ multiply Five.C ∣ ν 9 ∣₂ 2 6
      ∙ cong (pos 2 ℤ[ Five.C ]·_) (sym β-top) ∙ sym (homPresℤ· Five.top β (pos 2)))

  period-β : pos 4 ℤ[ Five.A ]· β ≡ H.1g
  period-β = multiply Five.A β 2 2 ∙ cong (pos 2 ℤ[ Five.A ]·_) (sym second-column)
    ∙ Right.twice Y 13 α

J = π'Gr 18 (S₊∙ 16)
K = π'Gr 18 (S₊∙ 17)
r = pos 3 ℤ[ J ]· ∣ ν 11 ∣₂
s = ∣ η 14 ∘∙ η 15 ∣₂

abstract
  first-row : pos 4 ℤ[ J ]· r ≡ fst (π'∘∙Hom 18 (η 13)) s
  first-row = sym (multiply J ∣ ν 11 ∣₂ 4 3) ∙ sym (Cube.suspend 11)
    ∙ cong ∣_∣₂ (∘∙-assoc (η 13) (η 14) (η 15))

  second-row : pos 2 ℤ[ K ]· s ≡ 1π' 19
  second-row = Right.twice (S₊∙ 17) 15 ∣ η 14 ∣₂
