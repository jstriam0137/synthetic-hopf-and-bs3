{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TwentySeventhAxis where

-- The Hopf value is κ₁₃ or its translate by 8σ₁₃². Its stabilization
-- is κ for every choice of generator in the twentieth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import ChosenCharts using (C; _⊕_)
open import NineteenSquareLine using (A₁₁; mark; mid; first; killed; involution; test; Bit; twenty-five-eleven)
open import NineteenSixSaturation using (i)
open import FourteenSelected using (choice)
open import KappaAxesMark using (module Marked; up₁₁; up₁₃)
open import FourteenStable using (κ; exponent)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import TwentySeventhCharacter using (axis; entry; bit; two; on-generator; module Over)
open import SevenRestriction using (encode; u)
open import NineteenSixBound using (module Cup)
open import TwentySeventhTransfer using (A₇)
import StemThree.TwoPrimaryReadout as Power
open IsGroupHom

private
  e = twenty-five-eleven
  module A = GroupStr (snd A₁₁)
  module B = GroupStr (snd (C 16))
  module D = GroupStr (snd Bit)
  G = Stem.G 14 0
  module S = GroupStr (snd G)
  left : GroupHom (C 16 ⊕ Bit) (C 16)
  left = fst , makeIsGroupHom (λ _ _ → refl)
  project = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) left
  module Line = Chart 15 (C 16) idGroupEquiv
  j = fst project entry

κ₁₁ = fst (fst e) (fzero , fone)

private
  abstract
    off : isInKer test (fst i j)
    off = cong (fst f) (sym (Line.generates j)) ∙ homPresℤ· f fone (pos (fst j))
      ∙ cong (pos (fst j) ℤ[ Bit ]·_) (cong (fst test) mark ∙ killed) ∙ rUnitℤ· Bit _
      where
      f : GroupHom (C 16) Bit
      f = compGroupHom i test

    pair : (fst i j A.· κ₁₁) ≡ entry
    pair = sym (pres· (snd e) (j , fzero) (fzero , fone))
      ∙ cong (fst (fst e)) (≡-× (B.·IdR j) (D.·IdL fone ∙ sym bit)) ∙ secEq (fst e) entry

    dead : isInKer up₁₁ mid
    dead = homPresℤ· up₁₁ first (pos 8) ∙ Power.multiply G (fst up₁₁ first) 4 2
      ∙ cong (pos 4 ℤ[ G ]·_) (exponent (fst up₁₁ first)) ∙ rUnitℤ· G _

abstract
  coordinates : (entry ≡ κ₁₁) ⊎ (entry ≡ mid A.· κ₁₁)
  coordinates = Sum.map (λ p → sym pair ∙ cong (A._· κ₁₁) p ∙ A.·IdL _)
    (λ p → sym pair ∙ cong (A._· κ₁₁) p)
    (involution _ off (send {n = 2} i j (send {n = 2} project entry two)))

  stable : fst up₁₃ axis ≡ κ
  stable = Sum.rec (λ p → cong (fst up₁₁) p ∙ Marked.Kappa.eleven choice)
    (λ p → cong (fst up₁₁) p ∙ pres· (snd up₁₁) mid κ₁₁
      ∙ cong₂ S._·_ dead (Marked.Kappa.eleven choice) ∙ S.·IdL _) coordinates

  hopf : (h : Cup.James) (p : Cup.Agreement encode u h) (x : fst A₇) →
    ¬ Period 12 A₇ x → fst up₁₃ (fst (Over.H h p) x) ≡ κ
  hopf h p x n = cong (fst up₁₃) (on-generator h p x n) ∙ stable
