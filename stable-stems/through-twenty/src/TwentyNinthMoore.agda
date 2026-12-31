{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyNinthMoore where

-- The short axis κ₁₀ gives a coextension on the Moore space.
-- The η₁₂-surjection corrects its lift. Twice the resulting class
-- (up to sign) is detected by the smaller spherical bracket.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import LowProducts using (ν)
open import ThreeByThree using (send; Period)
open import LowMooreAdjoint using (S; s; down)
open import SuspendedCofiber using (module Adjunction)
open Adjunction using (up∙)
open import TwentyMooreEntries using (M; A)
open import TwentyMooreBracket using (C; Switch; module At)
open import FourteenSelected using (choice; twenty-four-ten)
open import KappaAxesMark using (module Marked; up₁₀)
import FourteenBinary
import SixteenLeftEta
import MooreUnitPair as P
import MooreUnitAction as Action
import MooreEtaHalf as Half
import MooreUnitResult
open ST using (∣_∣₂)

κ₁₀ : fst A
κ₁₀ = fst (fst twenty-four-ten) (fzero , fone)
module B = At (ν 4)

private
  u = idfun∙ (S M)
  abstract
    switch : Switch
    switch h = cong (pos 2 ℤ[ C ]·_) (sym (cong ∣_∣₂ (∘∙-idʳ (s h))))
      ∙ Half.Into.double (S M) 27 u h (up∙ 2 P.switch)
        (Action.shifted MooreUnitResult.shift 2 (down u))
      ∙ cong ∣_∣₂ (∘∙-idʳ _)

abstract
  order : Period 2 A κ₁₀
  order = send {n = 2} (GroupEquiv→GroupHom twenty-four-ten) (fzero , fone) refl

  stabilizes : fst up₁₀ κ₁₀ ≡ FourteenBinary.κ
  stabilizes = Marked.Kappa.ten choice

  value : B.Result κ₁₀
  value = B.Given.value (fourth-stem 3) (fifth-stem 2) SixteenLeftEta.onto-left switch κ₁₀ order
