{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthSigmaNuMark where

-- The two columns of the quadratic comparison agree already on S⁵.
-- Their common double suspension is the nonzero class 12δν₁₄.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.SeventhRange using () renaming (projection to σ)
import FiveClassification
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LowProducts using (η; η²; ν)
open import BS3OctonionicProjection using (projection)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesDescent using (double)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; E₅; E₆)
open import OctonionicSquare using (module Tenth)
open import TenthOddCriterion using (period)
open import HopfLiftDesuspension using (suspend-composite-at)
import TenthJoinParity as Join
import FifthInvolution as V
import OctonionicInvolution as O
import StemSeven.EtaPre as Pre
import NineSquareEta as N
import JamesOddLower
import SixClassification as Six
open IsGroupHom

b = η² 2 ∘∙ projection
left = ∣ η 2 ∘∙ b ∣₂
by-ν = Pre.With.At.by (ν 6) (S₊∙ 5)
right = fst by-ν V.u

private
  module B = GroupStr (snd (A 5))
  module T = GroupStr (snd (A 7))
  by-ν₁₄ = Pre.With.At.by (ν 8) (S₊∙ 7)
  o = Tenth.X.bottom

  abstract
    natural : (x : fst V.A) → fst to-seven (fst by-ν x) ≡ fst by-ν₁₄ (fst double x)
    natural = S.elim (λ _ → S.isSetPathImplicit) λ g →
      cong (fst E₆) (cong ∣_∣₂ (suspend-composite-at 11 14 g (ν 7)))
        ∙ cong ∣_∣₂ (suspend-composite-at 12 15 (suspMap 11 g) (ν 8))

    twice : Period 2 (A 7) N.obstruction
    twice = sym (multiply (A 7) o 2 12) ∙ period o

    octonion : fst to-seven right ≡ N.obstruction
    octonion = natural V.u ∙ cong (fst by-ν₁₄) (V.marked ∙ O.Power.reads O.δ 60)
      ∙ homPresℤ· by-ν₁₄ ∣ O.δ ∣₂ (pos 60)
      ∙ cong (pos 60 ℤ[ A 7 ]·_) (cong (fst by-ν₁₄) O.representative)
      ∙ multiply (A 7) o 5 12 ∙ sym (T.·IdR _)
      ∙ snd (inverse 2 5 1 2 refl) (A 7) N.obstruction twice

    chain : fst to-seven left ≡ N.obstruction
    chain = cong (fst E₆) (cong ∣_∣₂
        (cong (suspMap 14) (sym (∘∙-assoc (η 2) (η² 2) projection))
          ∙ suspend-composite-at 7 14 (η 2 ∘∙ η² 2) projection
          ∙ cong (_∘∙ σ 0) (suspend-composite-at 5 7 (η 2) (η² 2))))
      ∙ cong ∣_∣₂ (suspend-composite-at 8 15 (η 3 ∘∙ η² 3) (σ 0)
          ∙ cong (_∘∙ σ 1) (suspend-composite-at 6 8 (η 3) (η² 3))) ∙ Join.cube

    two-right : Period 2 (A 5) right
    two-right = send {n = 2} by-ν V.u V.order

    two-left : Period 2 (A 5) left
    two-left = send {n = 2} (π'∘∙Hom 14 (η 2)) ∣ b ∣₂
      (cong (pos 2 ℤ[ Six.A₆ ]·_) (sym (secEq (fst Six.suspension) ∣ b ∣₂))
        ∙ send {n = 2} Six.E₅ u (FiveClassification.exponent u))
      where
      u : fst Six.A₅
      u = invEq (fst Six.suspension) ∣ b ∣₂

abstract
  same : left ≡ right
  same = sym (B.·IdR left) ∙ cong (left B.·_) (sym (B.·InvL right))
    ∙ B.·Assoc _ _ _ ∙ cong (B._· right) kill ∙ B.·IdL right
    where
    x : fst (A 5)
    x = left B.· B.inv right
    two : Cubical.Algebra.Group.Morphisms.GroupHom (A 5) (A 5)
    two = Torsion.scale (A 5) (π'-comm 13 {A = S₊∙ 5}) 2
    p : Period 2 (A 5) x
    p = pres· (snd two) left (B.inv right)
      ∙ cong₂ B._·_ two-left (presinv (snd two) right ∙ cong B.inv two-right
        ∙ GroupTheory.inv1g (A 5)) ∙ B.·IdL _
    q : Period 3 (A 5) x
    q = JamesOddLower.triple-kernel x
      (pres· (snd to-seven) left (B.inv right)
        ∙ cong₂ T._·_ chain (presinv (snd to-seven) right ∙ cong T.inv octonion) ∙ T.·InvR _)
    kill : x ≡ B.1g
    kill = sym (snd (inverse 2 3 1 1 refl) (A 5) x p) ∙ B.·IdR _ ∙ q
