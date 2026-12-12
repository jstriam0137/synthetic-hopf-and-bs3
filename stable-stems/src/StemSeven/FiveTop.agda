{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FiveTop where

-- The reduced top square on the Hopf cone has exact order five.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import StemSeven.Projection using (Projection; SphereFibre)
import StemSeven.HopfFifthSquare as S
import StemSeven.HopfLoopPower as HP
import StemSeven.FiveKernel as F
import StemSeven.TorsionTransfer as TT

private
  U : (A : Group₀) → fst A → fst A
  U A x = m x (m x (m x (m x x))) where m = GroupStr._·_ (snd A)
  abstract
    five : (A B : Group₀) (f : GroupHom A B) (x : fst A) →
      fst f (U A x) ≡ GroupStr.1g (snd B) →
      pos 5 ℤ[ B ]· fst f x ≡ GroupStr.1g (snd B)
    five A B f x p = sym (homPresℤ· f x (pos 5)) ∙ cong (fst f)
      (cong (m x) (cong (m x) (cong (m x) (cong (m x) (GroupStr.·IdR (snd A) x))))) ∙ p
      where
      m : fst A → fst A → fst A
      m = GroupStr._·_ (snd A)

module On (h : Projection) (s : SphereFibre h) where
  open HP.On h using (C)
  open S.On h using (square; dimension; survives)
  open F.For C public using (B; module H; red)
  top = red square
  abstract
    order : pos 5 ℤ[ B ]· top ≡ H.1g
    order = five (coHomGr 16 C) B (F.mod-five C) square (F.For.kills C square)

    nonzero : ¬ top ≡ H.1g
    nonzero p = survives s (F.For.With.exact C dimension square p)

    unit : (k : ℕ) → TT.Inverse 5 k → ¬ pos k ℤ[ B ]· top ≡ H.1g
    unit k (i , inv) p = nonzero (sym (inv B top order)
      ∙ cong (pos i ℤ[ B ]·_) p ∙ rUnitℤ· B (pos i))
