{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthCubicSquare where

-- The second divided power on ΩS¹³ pulls back to 10 D₆ on ΩS⁵.
-- First compute D₃ D₃ by cancellation against D₁ D₂.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣)
open import StemSeven.JamesPowers using (mul; right; left)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FiveClasses using (encode)
open import FiveVanish using (connected₄)
open import FiveRestriction using (U)
open import EvenWordSquare using (module Four)
open import FourthWordPower using (next; quartic; third)
open import FifthWordPower using (quintic; fifth; advance)
open import FifthCubicProduct using (y; z; product)
open import FifthCubicInvariant using (James; Agreement)
open import SevenRestriction using (u; letter; module Target)
open import JamesFourthSix using (module Q; commute₁₂; second)
import JamesWordCancellation

sixth = next 20 quintic

private
  module A (k : ℕ) = JamesWordCancellation.On.At.Along 2 k connected₄ encode 6
  module B = Q.Even commute₁₂
  G = coHomGr 24 U
  x : coHom 4 U
  x = S.∣ Four.linear ∘ fst encode ∣₂
  v : coHom 20 U
  v = S.∣ quintic ∘ fst encode ∣₂
  w : coHom 24 U
  w = S.∣ sixth ∘ fst encode ∣₂

  e = elim.isIsoPrecompose (toSusp (S₊∙ 12)) 14
    (λ _ → coHomK 12 , Tr.isOfHLevelTrunc 14)
    (isConnectedFunSubtr 14 10 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12)))

  abstract
    letter-agrees : Q.linear ∘ fst Target.encode ≡ u
    letter-agrees = isoFunInjective e (Q.linear ∘ fst Target.encode) u
      (funExt λ t → cong Q.linear (Target.one t) ∙ rUnitₖ 12 _ ∙ sym (letter t))

    reassociate : x ⌣ (y ⌣ z) ≡ (x ⌣ y) ⌣ z
    reassociate = assoc-⌣ 4 8 12 x y z
      ∙ cong (λ p → subst (λ k → coHom k U) p ((x ⌣ y) ⌣ z))
        (isSetℕ _ _ (sym (PlusBis.+'-assoc 4 8 12)) refl) ∙ transportRefl _

    square : z ⌣ z ≡ mul 20 w
    square = A.cancel 2 (z ⌣ z) (mul 20 w)
      (sym (left 12 12 3 z z) ∙ cong (_⌣ z) (sym (third (fst encode)))
        ∙ sym reassociate ∙ cong (x ⌣_) product ∙ right 4 20 10 x v
        ∙ cong (mul 10) (advance 15 5 quartic fifth (fst encode))
        ∙ sym (multiply G w 10 6) ∙ multiply G w 3 20)

abstract
  formula : (h : James) → Agreement h →
    S.∣ second ∘ fst h ∣₂ ≡ mul 10 S.∣ sixth ∘ fst encode ∣₂
  formula h p = A.cancel 1 S.∣ second ∘ fst h ∣₂ (mul 10 w)
    (sym (B.divided 0 (fst Target.encode ∘ fst h))
      ∙ cong (λ t → t ⌣ t) (cong (λ l → S.∣ l ∘ fst h ∣₂) letter-agrees ∙ p)
      ∙ square ∙ multiply G w 2 10)
