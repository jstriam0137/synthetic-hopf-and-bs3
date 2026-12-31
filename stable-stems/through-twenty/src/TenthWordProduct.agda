{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthWordProduct where

-- Dividing the two expressions for D₁²D₈ by two in integral
-- cohomology supplies the missing binomial coefficient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
open import Cubical.Data.Nat using (ℕ; suc; _·_; isSetℕ; snotz; module PlusBis)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupIso; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣)
open import StemSeven.ProjectiveExtension using (L)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.WordCoordinates using (D₁; encode; tenth)
open import StemSeven.MiddleCoordinates using (D₂)
open import StemSeven.JamesPowers using (mul; right; left; square; Power)
import StemSeven.WordDerivative as Deriv
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import TwelfthJamesColumn using (module Eighth; module Coefficient)
open Eighth using (octic; eighth)
open Coefficient using (D₈)
open import EighthDividedPower using (module Next)
open import JamesNinthColumn using (module Nine; ninth-product)
open Nine renaming (word to ninth)

module Ten = Next 15 9 octic ninth (λ _ _ → refl)
open Ten public renaming (word to decic)
abstract
  tenth-product : Power 18 10 ninth decic
  tenth-product = Ten.coefficient ninth-product

D₉ : coHom 18 L
D₉ = ST.∣ ninth ∘ fst encode ∣₂
D₁₀ : coHom 20 L
D₁₀ = ST.∣ decic ∘ fst encode ∣₂

private
  G = coHomGr 20 L
  coordinate₁₂ = compGroupIso (invGroupIso (coHomIso 12 (equivToIso encode)))
    (compGroupIso (Deriv.On.shift 10)
      (compGroupIso (coHomIso 10 (equivToIso encode)) (fst tenth)))
  coordinate₁₆ = compGroupIso (invGroupIso (coHomIso 16 (equivToIso encode)))
    (compGroupIso (Deriv.On.shift 14) (compGroupIso (Deriv.On.shift 12)
      (compGroupIso (coHomIso 12 (equivToIso encode)) coordinate₁₂)))

  coordinate₂₀ = compGroupIso (invGroupIso (coHomIso 20 (equivToIso encode)))
    (compGroupIso (Deriv.On.shift 18) (compGroupIso (Deriv.On.shift 16)
      (compGroupIso (coHomIso 16 (equivToIso encode)) coordinate₁₆)))

  abstract
    cancel : (d : ℕ) (coord : GroupIso (coHomGr d L) ℤGroup)
      (k : ℕ) (u v : coHom d L) → mul (suc k) u ≡ mul (suc k) v → u ≡ v
    cancel d coord k u v p = isoFunInjective (fst coord) u v
      (·lCancel n (fst read u) (fst read v)
        (ℤ·≡· n (fst read u) ∙ sym (homPresℤ· read u n)
        ∙ cong (fst read) p ∙ homPresℤ· read v n
        ∙ sym (ℤ·≡· n (fst read v))) (λ q → snotz (cong abs q)))
      where
      n : ℤ
      n = pos (suc k)
      read : GroupHom (coHomGr d L) ℤGroup
      read = GroupIso→GroupHom coord

    reassociate : D₁ ⌣ (D₁ ⌣ D₈) ≡ (D₁ ⌣ D₁) ⌣ D₈
    reassociate = assoc-⌣ 2 2 16 D₁ D₁ D₈
      ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₈))
        (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 16)) refl) ∙ transportRefl _

abstract
  divided : D₂ ⌣ D₈ ≡ mul 45 D₁₀
  divided = cancel 20 coordinate₂₀ 1 _ _
    (sym (left 4 16 2 D₂ D₈) ∙ cong (_⌣ D₈) (sym (square (fst encode)))
      ∙ sym reassociate ∙ cong (D₁ ⌣_) (ninth-product (fst encode))
      ∙ right 2 18 9 D₁ D₉ ∙ cong (mul 9) (tenth-product (fst encode))
      ∙ sym (multiply G D₁₀ 9 10) ∙ multiply G D₁₀ 2 45)
