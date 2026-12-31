{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicProduct where

-- H₃ on ΩS³. The pure coefficients are 1, 10 and 280.
-- Multiplying by the first two divided powers gives 4, 10, 70, 280, 2800, 15400.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
open import Cubical.Data.Nat using (ℕ; _·_; suc; isSetℕ; snotz; module PlusBis)
open import Cubical.Algebra.Group.Morphisms using (GroupIso; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupIso; invGroupIso)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.ProjectiveExtension using (L)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.WordCoordinates using (D₁; D₄; D₅; encode; tenth)
open import StemSeven.MiddleCoordinates using (D₂; D₃)
open import StemSeven.JamesPowers using (mul; right; left; square; third; fourth; fifth)
open import NineJamesPowers using (sextic; sixth)
open import SeventhDividedPower using (septic; seventh)
open import EighthDividedPower using (octic; eighth; module Next)
open import ThirdCubicInvariant using (James; Agreement; module Target)
import StemSeven.WordDerivative as Deriv
import JamesWordClasses
import SevenWordPowers
import Cubical.HITs.Truncation as Tr

open import CircleEleventhPower using (module Eleven; D₁₁; twenty-two)

module W = JamesWordClasses.At 4

module Ninth = Next 13 8 septic octic (λ _ _ → refl)
open Ninth renaming (word to ninth)
module Tenth = Next 15 9 octic ninth (λ _ _ → refl)
open Tenth using () renaming (word to tenth-power)

D₆ : coHom 12 L
D₆ = ST.∣ sextic ∘ fst encode ∣₂
D₇ : coHom 14 L
D₇ = ST.∣ septic ∘ fst encode ∣₂
D₈ : coHom 16 L
D₈ = ST.∣ octic ∘ fst encode ∣₂
D₉ : coHom 18 L
D₉ = ST.∣ ninth ∘ fst encode ∣₂
D₁₀ : coHom 20 L
D₁₀ = ST.∣ tenth-power ∘ fst encode ∣₂

private
  coordinate₁₂ = compGroupIso (invGroupIso (coHomIso 12 (equivToIso encode)))
    (compGroupIso (Deriv.On.shift 10)
      (compGroupIso (coHomIso 10 (equivToIso encode)) (fst tenth)))
  coordinate₁₆ = compGroupIso (invGroupIso (coHomIso 16 (equivToIso encode)))
    (compGroupIso (Deriv.On.shift 14) (compGroupIso (Deriv.On.shift 12)
      (compGroupIso (coHomIso 12 (equivToIso encode)) coordinate₁₂)))

  coordinate₁₈ = compGroupIso (invGroupIso (coHomIso 18 (equivToIso encode)))
    (compGroupIso (Deriv.On.shift 16)
      (compGroupIso (coHomIso 16 (equivToIso encode)) coordinate₁₆))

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

    even : {A : Type₀} (x y : coHom 6 A) → x ⌣ y ≡ y ⌣ x
    even {A} x y = gradedComm-⌣ 6 6 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x))
        (isSetℕ _ _ (PlusBis.+'-comm 6 6) refl) ∙ transportRefl _

    normalized : W.linear ∘ fst Target.encode ≡ Target.u
    normalized = isoFunInjective (elim.isIsoPrecompose (toSusp (S₊∙ 6)) 8
      (λ _ → coHomK 6 , Tr.isOfHLevelTrunc 8)
      (isConnectedFunSubtr 8 4 _ (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6))))
      (W.linear ∘ fst Target.encode) Target.u (funExt λ x → cong W.linear (Target.one x) ∙ W.one x ∙ sym (Target.letter x))

    two-three : D₂ ⌣ D₃ ≡ mul 10 D₅
    two-three = cancel 10 (fst tenth) 1 (D₂ ⌣ D₃) (mul 10 D₅)
      (sym (left 4 6 2 D₂ D₃) ∙ cong (_⌣ D₃) (sym (square (fst encode)))
        ∙ sym assoc ∙ cong (D₁ ⌣_) (fourth (fst encode))
        ∙ right 2 8 4 D₁ D₄ ∙ cong (mul 4) (fifth (fst encode))
        ∙ sym (multiply (coHomGr 10 L) D₅ 4 5) ∙ multiply (coHomGr 10 L) D₅ 2 10)
      where
      assoc : D₁ ⌣ (D₁ ⌣ D₃) ≡ (D₁ ⌣ D₁) ⌣ D₃
      assoc = assoc-⌣ 2 2 6 D₁ D₁ D₃
        ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₃))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 6)) refl) ∙ transportRefl _

    three-three : D₃ ⌣ D₃ ≡ mul 20 D₆
    three-three = cancel 12 coordinate₁₂ 2 (D₃ ⌣ D₃) (mul 20 D₆)
      (sym (left 6 6 3 D₃ D₃) ∙ cong (_⌣ D₃) (sym (third (fst encode)))
        ∙ sym assoc ∙ cong (D₁ ⌣_) (two-three)
        ∙ right 2 10 10 D₁ D₅ ∙ cong (mul 10) (sixth (fst encode))
        ∙ sym (multiply (coHomGr 12 L) D₆ 10 6) ∙ multiply (coHomGr 12 L) D₆ 3 20)
      where
      assoc : D₁ ⌣ (D₂ ⌣ D₃) ≡ (D₁ ⌣ D₂) ⌣ D₃
      assoc = assoc-⌣ 2 4 6 D₁ D₂ D₃
        ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₂) ⌣ D₃))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 4 6)) refl) ∙ transportRefl _

    two-six : D₂ ⌣ D₆ ≡ mul 28 D₈
    two-six = cancel 16 coordinate₁₆ 1 (D₂ ⌣ D₆) (mul 28 D₈)
      (sym (left 4 12 2 D₂ D₆) ∙ cong (_⌣ D₆) (sym (square (fst encode)))
        ∙ sym assoc ∙ cong (D₁ ⌣_) (seventh (fst encode))
        ∙ right 2 14 7 D₁ D₇ ∙ cong (mul 7) (eighth (fst encode))
        ∙ sym (multiply (coHomGr 16 L) D₈ 7 8) ∙ multiply (coHomGr 16 L) D₈ 2 28)
      where
      assoc : D₁ ⌣ (D₁ ⌣ D₆) ≡ (D₁ ⌣ D₁) ⌣ D₆
      assoc = assoc-⌣ 2 2 12 D₁ D₁ D₆
        ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₆))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 12)) refl) ∙ transportRefl _

    two-nine : D₂ ⌣ D₉ ≡ mul 55 D₁₁
    two-nine = cancel 22 (fst twenty-two) 1 (D₂ ⌣ D₉) (mul 55 D₁₁)
      (sym (left 4 18 2 D₂ D₉) ∙ cong (_⌣ D₉) (sym (square (fst encode)))
        ∙ sym assoc ∙ cong (D₁ ⌣_) (Tenth.coefficient (Ninth.coefficient eighth) (fst encode))
        ∙ right 2 20 10 D₁ D₁₀
        ∙ cong (mul 10) (Eleven.coefficient (Tenth.coefficient (Ninth.coefficient eighth)) (fst encode))
        ∙ sym (multiply (coHomGr 22 L) D₁₁ 10 11) ∙ multiply (coHomGr 22 L) D₁₁ 2 55)
      where
      assoc : D₁ ⌣ (D₁ ⌣ D₉) ≡ (D₁ ⌣ D₁) ⌣ D₉
      assoc = assoc-⌣ 2 2 18 D₁ D₁ D₉
        ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₉))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 18)) refl) ∙ transportRefl _

    three-six : D₃ ⌣ D₆ ≡ mul 84 D₉
    three-six = cancel 18 coordinate₁₈ 2 (D₃ ⌣ D₆) (mul 84 D₉)
      (sym (left 6 12 3 D₃ D₆) ∙ cong (_⌣ D₆) (sym (third (fst encode)))
        ∙ sym assoc ∙ cong (D₁ ⌣_) (two-six)
        ∙ right 2 16 28 D₁ D₈ ∙ cong (mul 28) (Ninth.coefficient eighth (fst encode))
        ∙ sym (multiply (coHomGr 18 L) D₉ 28 9) ∙ multiply (coHomGr 18 L) D₉ 3 84)
      where
      assoc : D₁ ⌣ (D₂ ⌣ D₆) ≡ (D₁ ⌣ D₂) ⌣ D₆
      assoc = assoc-⌣ 2 4 12 D₁ D₂ D₆
        ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₂) ⌣ D₆))
          (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 4 12)) refl) ∙ transportRefl _

    scaled : (d e l m : ℕ) (a : coHom d L) (x b : coHom e L)
      (z : coHom (PlusBis._+'_ d e) L) → x ≡ mul l b → a ⌣ b ≡ mul m z → a ⌣ x ≡ mul (l · m) z
    scaled d e l m a x b z r t = cong (a ⌣_) r ∙ right d e l a b
      ∙ cong (mul l) t ∙ sym (multiply (coHomGr (PlusBis._+'_ d e) L) z l m)

module On (h : James) (a : Agreement h) where
  w = fst Target.encode ∘ fst h
  E₁ : coHom 6 L
  E₁ = ST.∣ W.linear ∘ w ∣₂
  E₂ : coHom 12 L
  E₂ = ST.∣ W.quadratic ∘ w ∣₂
  E₃ : coHom 18 L
  E₃ = ST.∣ W.cubic ∘ w ∣₂

  abstract
    six : E₁ ≡ D₃
    six = cong (λ (z : Target.V → coHomK 6) → ST.∣ z ∘ fst h ∣₂) normalized ∙ a

    eight : D₁ ⌣ E₁ ≡ mul 4 D₄
    eight = cong (D₁ ⌣_) six ∙ fourth (fst encode)

    ten : D₂ ⌣ E₁ ≡ mul 10 D₅
    ten = cong (D₂ ⌣_) six ∙ two-three

    twelve : E₂ ≡ mul 10 D₆
    twelve = cancel 12 coordinate₁₂ 1 E₂ (mul 10 D₆)
      (sym (SevenWordPowers.Square.Even.twice 4 even w)
        ∙ cong₂ _⌣_ six six ∙ three-three ∙ multiply (coHomGr 12 L) D₆ 2 10)

    fourteen : D₁ ⌣ E₂ ≡ mul 70 D₇
    fourteen = scaled 2 12 10 7 D₁ E₂ D₆ D₇ twelve (seventh (fst encode))

    sixteen : D₂ ⌣ E₂ ≡ mul 280 D₈
    sixteen = scaled 4 12 10 28 D₂ E₂ D₆ D₈ twelve two-six

    eighteen : E₃ ≡ mul 280 D₉
    eighteen = cancel 18 coordinate₁₈ 2 E₃ (mul 280 D₉)
      (sym (SevenWordPowers.third w)
        ∙ cong₂ _⌣_ six twelve ∙ right 6 12 10 D₃ D₆ ∙ cong (mul 10) three-six
        ∙ sym (multiply (coHomGr 18 L) D₉ 10 84) ∙ multiply (coHomGr 18 L) D₉ 3 280)

    twenty : D₁ ⌣ E₃ ≡ mul 2800 D₁₀
    twenty = scaled 2 18 280 10 D₁ E₃ D₉ D₁₀ eighteen
      (Tenth.coefficient (Ninth.coefficient eighth) (fst encode))

    last : D₂ ⌣ E₃ ≡ mul 15400 D₁₁
    last = scaled 4 18 280 55 D₂ E₃ D₉ D₁₁ eighteen two-nine
