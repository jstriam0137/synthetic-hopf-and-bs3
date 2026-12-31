{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyNineteenMono where

-- W₁₉η vanishes by interchange. Its composite with a second
-- Hopf map accounts for the entire kernel of suspension on S¹⁹.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Sum as Sum using ()
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem; second-stem-at-one)
open import WhiteheadReadout using (module TwoCases)
open import MuProduct using (module Right)
open import LowProducts using (η; η²; η·η; module ηη)
open import IndexedSuspension using (same)
import NineteenEtaDeath
import EtaSuspensionMarks as M
import JamesSuspension
open ST using (∣_∣₂)
open IsGroupHom

module Column = JamesSuspension.Next 17 36 using (module Current; module J; E)
open Column public using (E)
open Column.Current public using (attaching)
pre = Right.by-η (S₊∙ 19) 35

private
  module Order = TwoCases (second-stem 33) using (cases; one)
  abstract
    square : Order.one ≡ ∣ η 34 ∘∙ η 35 ∣₂
    square = second-stem-at-one 33
      ∙ cong ∣_∣₂ (same 38 36 (η² 33) (Stem.suspend 2 (η² 0) 33) (M.square 33))
      ∙ sym (η·η 33)
      ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 37 36 (ηη.left 33) (η 34) (M.left 33))
        (same 38 37 (ηη.right 33) (η 35) (M.right 33)))

abstract
  zero : (x : π' 39 (S₊∙ 37)) → isInKer attaching x
  zero x = Sum.rec (λ z → cong (fst attaching) z ∙ pres1 (snd attaching))
    (λ p → cong (fst attaching) (p ∙ square)
      ∙ cong ∣_∣₂ (sym (∘∙-assoc Column.J.W.w (η 34) (η 35)))
      ∙ cong (fst pre) (NineteenEtaDeath.zero ∣ η 34 ∣₂) ∙ pres1 (snd pre)) (Order.cases x)

  injective : isInjective E
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ zero v })
    (Column.Current.preimage (16 , refl) (15 , refl) x p)
