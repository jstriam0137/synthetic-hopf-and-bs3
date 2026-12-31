{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenUpperKernel where

-- Two nonzero Whitehead columns in stem 14 imply that E₁₃ and
-- E₁₄ are onto one degree higher. The divisibility of W₁₄η by two
-- kills W₁₄η² and upgrades the second surjection to an equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base as Sum using ()
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem; second-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (η; η²; η·η; module ηη; module StableRight)
open import IndexedSuspension using (same)
open import StemThree.TwoPrimaryReadout using (multiply)
open import WhiteheadReadout using (module TwoCases)
open import FourteenTopAxes using (A₁₄; σ²₁₄; Live; module With)
import EtaSuspensionMarks as Mark
import JamesSuspension as J
open IsGroupHom
open ST using (∣_∣₂)

module Thirteen = J.Next 11 25
module Fourteen = J.Next 12 26
B₁₃ = π'Gr 27 (S₊∙ 13)
B₁₄ = π'Gr 28 (S₊∙ 14)
B₁₅ = π'Gr 29 (S₊∙ 15)
E₁₃ = Thirteen.E
E₁₄ = Fourteen.E

private
  module A = TwoCases (first 24) using (cases)
  module B = TwoCases (second-stem 21) using (cases)
  module C = TwoCases (second-stem 23) using (cases; one)
  pre = StableRight.precompose 1 25 (η 25) (S₊∙ 14)
  d = Fourteen.Current.attaching

  abstract
    square : C.one ≡ ∣ η 24 ∘∙ η 25 ∣₂
    square = second-stem-at-one 23
      ∙ cong ∣_∣₂ (same 28 26 (η² 23) (Stem.suspend 2 (η² 0) 23) (Mark.square 23))
      ∙ sym (η·η 23)
      ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 27 26 (ηη.left 23) (η 24) (Mark.left 23))
        (same 28 27 (ηη.right 23) (η 25) (Mark.right 23)))

    two : (x : fst A₁₄) → pos 2 ℤ[ B₁₄ ]· fst pre x ≡ 1π' 29
    two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      let post = π'∘∙Hom 28 g
          v = ∣ η 25 ∣₂
      in sym (homPresℤ· post v (pos 2))
         ∙ cong (fst post) (Chart.period 1 _ (first 25) v) ∙ pres1 (snd post)

module At (live : Live) where
  open With live
  abstract
    thirteen : isSurjective E₁₃
    thirteen = Thirteen.InRange.onto (10 , refl) (9 , refl)
      λ x p → Sum.rec (λ z → z) (λ q → Empty.rec
        (second-live (cong (fst Thirteen.attaching) (sym q) ∙ p))) (B.cases x)

    fourteen : isSurjective E₁₄
    fourteen = Fourteen.InRange.onto (12 , refl) (11 , refl)
      λ x p → Sum.rec (λ z → z) (λ q → Empty.rec
        (first-live (cong (fst Fourteen.attaching) (sym q) ∙ p))) (A.cases x)

    square-zero : isInKer d C.one
    square-zero = cong (fst d) square
      ∙ cong ∣_∣₂ (sym (∘∙-assoc Fourteen.J.W.w (η 24) (η 25)))
      ∙ cong (fst pre) (cong (fst Fourteen.attaching) (sym (first-at-one 24)) ∙ sym first-mark
        ∙ multiply A₁₄ σ²₁₄ 2 2)
      ∙ homPresℤ· pre _ (pos 2) ∙ two _

    mono : isInjective E₁₄
    mono x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ Sum.rec
      (λ a → cong (fst d) a ∙ pres1 (snd d)) (λ a → cong (fst d) a ∙ square-zero) (C.cases v) })
      (Fourteen.Current.preimage (11 , refl) (10 , refl) x p)

  step : GroupEquiv B₁₄ B₁₅
  step = BijectionIsoToGroupEquiv (bijIso E₁₄ mono fourteen)
