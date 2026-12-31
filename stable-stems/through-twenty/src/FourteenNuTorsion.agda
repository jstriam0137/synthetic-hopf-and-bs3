{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenNuTorsion where

-- The image of ν₇ in the fourteenth diagonal has exponent two.
-- Every input is E³y, so the product is E² of E(ν₄ y).  The
-- latter is already an involution by the quaternionic calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.FourthStem using (q)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate; module Post)
open import LowProducts using (ν)
open import ElevenHighKernel using (A₉; A₁₀; E₉)
open import ZetaDescent using (onto-double; onto-nine)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import FourteenFifthComplete using (image-four)

by-ν₇ = π'∘∙Hom 20 (ν 2)
by-ν₉ = π'∘∙Hom 22 (ν 4)
E² = iterate 20 9 2

private
  B = π'Gr 20 (S₊∙ 7)
  up = iterate 18 4 2
  module C = Chart 503 A₁₀ (All.twenty-one-ten complete)

abstract
  twice : (x : fst A₁₀) → Period 2 B (fst by-ν₇ x)
  twice x = T.rec (S.squash₂ _ _) (λ { (v , t) →
    T.rec (S.squash₂ _ _) (λ { (u , s) →
      subst (Period 2 B) (Post.natural 17 6 3 q 3 u
        ∙ cong (fst by-ν₇) (cong (fst E₉) s ∙ t))
        (send {n = 2} up _ (image-four (fst (π'∘∙Hom 17 q) u))) })
    (onto-double v) }) (onto-nine x)

  even : (x : fst A₁₀) → Period 252 A₁₀ x → isInKer by-ν₇ x
  even x p = let y , t = C.divide 251 2 refl x p in
    cong (fst by-ν₇) (sym t) ∙ homPresℤ· by-ν₇ y (pos 2) ∙ twice y

  seven : (x : fst A₁₀) → Period 4 A₁₀ x → isInKer by-ν₇ x
  seven x p = even x (multiply A₁₀ x 63 4 ∙ cong (pos 63 ℤ[ A₁₀ ]·_) p ∙ rUnitℤ· A₁₀ (pos 63))

  suspended : (x : fst A₉) → Period 4 A₉ x → isInKer by-ν₇ (fst E₉ x)
  suspended x p = seven _ (send {n = 4} E₉ x p)

  nine : (x : fst A₁₀) → Period 4 A₁₀ x → isInKer by-ν₉ (fst E² x)
  nine x p = sym (Post.natural 20 9 6 (ν 2) 2 x)
    ∙ cong (fst (iterate 20 6 2)) (seven x p)
    ∙ Cubical.Algebra.Group.Morphisms.IsGroupHom.pres1 (snd (iterate 20 6 2))
