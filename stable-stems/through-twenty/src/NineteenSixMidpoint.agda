{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixMidpoint where

-- The central involution of the image of W₆ is canonical. Every
-- binary generator of order 32 has this same sixteenth multiple.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SixthTrace using (module W)
open import NineteenSixOrder using (Long; Exponent)
open import NineteenMuVariation public using (axis)
import SixteenSixDouble as D
import CyclicInvolutionMatch
open S using (∣_∣₂)
open import Cubical.Data.Nat using (ℕ; _^_; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ChosenCharts using (C)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import NineteenSixExact using (A₅; A₆; Y; E₅; H; sixteen; module On)
open import NineteenLowUpper using (A₇)
open import NineteenSquareLine using (first; mark)
open import NineteenSixBound using (E₆; attach)
open import NineteenSixSaturation using (i; d; cover)
import NineteenSixReading as R
import SixJames
import BinaryLineParity
open IsGroupHom

private
  module V = Chart 15 (C 16) idGroupEquiv
  module Match = CyclicInvolutionMatch.At {C 16} 15 idGroupEquiv 8 refl
  centre = pos 8 ℤ[ C 16 ]· V.generator
  abstract
    marked : fst d centre ≡ axis
    marked = homPresℤ· d V.generator (pos 8)
      ∙ cong (pos 8 ℤ[ A₆ ]·_) (cong (fst attach) mark)

    central : Period 2 (C 16) centre
    central = sym (multiply (C 16) V.generator 2 8) ∙ V.period _

    live : ¬ (centre ≡ (0 , tt))
    live p = snotz (V.detect 8 p)

    killed : (x : fst Y) → isInKer E₆ (fst attach x)
    killed = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong ∣_∣₂ (suspend-composite-at 10 24 W.w u)
      ∙ cong (S.map (_∘∙ suspMap 24 u)) (D.Section.zero W.w)
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

abstract
  two : Period 2 A₆ axis
  two = subst (Period 2 A₆) marked (send {n = 2} d centre central)

  off : isInKer E₆ axis
  off = cong (fst E₆) (sym marked) ∙ killed (fst i centre)

  from-five : isInIm E₅ axis
  from-five = T.rec T.squash₁ (λ { (h , p) → On.exact h p axis (cong (fst (H h)) (sym marked)
    ∙ R.On.even h p (fst i centre) (send {n = 2} i centre central)) }) SixJames.extension

module Given (mono : isInjective d) where
  abstract
    nonzero : ¬ (axis ≡ 1π' 25)
    nonzero p = live (mono _ (marked ∙ p))

    top : Exponent → (x : fst A₆) → Long x → pos 16 ℤ[ A₆ ]· x ≡ axis
    top exp x u = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
      ∙ cong (fst d) (Match.unique v centre (mono _ (homPresℤ· d v (pos 2)
        ∙ cong (pos 2 ℤ[ A₆ ]·_) t ∙ order)) central
          (λ p → snd u (sym t ∙ cong (fst d) p ∙ pres1 (snd d))) live)
      ∙ marked }) (cover 1 _ order zero)
      where
      y : fst A₆
      y = pos 16 ℤ[ A₆ ]· x
      order : Period 2 A₆ y
      order = sym (multiply A₆ x 2 16) ∙ fst u
      zero : isInKer E₆ y
      zero = homPresℤ· E₆ x (pos 16) ∙ multiply A₇ (fst E₆ x) 2 8
        ∙ cong (pos 2 ℤ[ A₇ ]·_) (exp 5 _ (send {n = 32} E₆ x (fst u))) ∙ rUnitℤ· A₇ (pos 2)

module Lift (inj : isInjective E₅) where
  choice : Σ[ x ∈ fst A₅ ] fst E₅ x ≡ axis
  choice = T.rec (λ { (x , p) (y , q) → Σ≡Prop (λ _ → S.squash₂ _ _)
    (isInjective→isMono E₅ inj (p ∙ sym q)) }) (λ v → v) from-five

  z = fst choice
  abstract
    period : Period 2 A₅ z
    period = inj _ (homPresℤ· E₅ z (pos 2) ∙ cong (pos 2 ℤ[ A₆ ]·_) (snd choice) ∙ two)
