{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenEtaSquare where

-- The marked W₁₈η is twice any lift of W₁₉. One further η kills it.
-- In the preceding column the attaching map is monic, hence E₁₈
-- here is both injective and onto.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem; second-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import WhiteheadReadout using (module TwoCases)
open import MuProduct using (module Right)
open import LowProducts using (η; η²; η·η; module ηη)
open import IndexedSuspension using (same)
open import EighteenUpperColumns using (A₁₈; module Eighteen; eighteen; w)
open import EighteenWhiteheadLift using (double; next)
open import EighteenDoubleKernel using (module Q₁₈)
import EtaSuspensionMarks as M
import JamesSuspension
open ST using (∣_∣₂)
open IsGroupHom

module Column = JamesSuspension.Next 16 34
open Column public using (E)
open Column.Current public using (attaching)
pre = Right.by-η (S₊∙ 18) 33
A = π'Gr 36 (S₊∙ 18)
B = π'Gr 37 (S₊∙ 19)

private
  module Order = TwoCases (second-stem 31)
  abstract
    square : Order.one ≡ ∣ η 32 ∘∙ η 33 ∣₂
    square = second-stem-at-one 31
      ∙ cong ∣_∣₂ (same 36 34 (η² 31) (Stem.suspend 2 (η² 0) 31) (M.square 31))
      ∙ sym (η·η 31)
      ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 35 34 (ηη.left 31) (η 32) (M.left 31))
        (same 36 35 (ηη.right 31) (η 33) (M.right 31)))

    twice : (x : fst A₁₈) → isInKer pre (pos 2 ℤ[ A₁₈ ]· x)
    twice x = homPresℤ· pre x (pos 2) ∙ period x
      where
      period : (y : fst A₁₈) → pos 2 ℤ[ A ]· fst pre y ≡ 1π' 37
      period = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        let p = π'∘∙Hom 36 g
        in sym (homPresℤ· p ∣ η 33 ∣₂ (pos 2))
          ∙ cong (fst p) (Chart.period 1 _ (first 33) _)
          ∙ pres1 (snd p)

abstract
  vanishes : isInKer pre Q₁₈.w
  vanishes = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst pre) (sym (double v t))
    ∙ twice v }) (eighteen w)

  zero : (x : π' 37 (S₊∙ 35)) → isInKer attaching x
  zero x = Sum.rec (λ z → cong (fst attaching) z ∙ pres1 (snd attaching))
    (λ p → cong (fst attaching) (p ∙ square)
      ∙ cong ∣_∣₂ (sym (∘∙-assoc Column.J.W.w (η 32) (η 33)))
      ∙ cong (fst pre) (cong (fst Eighteen.Current.attaching) (sym (first-at-one 32)))
      ∙ vanishes) (Order.cases x)

  injective : isInjective E
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ zero v })
    (Column.Current.preimage (15 , refl) (14 , refl) x p)

step : GroupEquiv A B
step = BijectionIsoToGroupEquiv (bijIso E injective next)
