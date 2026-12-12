{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixSplit where

-- Canonical coordinates on π₁₁(S⁶). The first is half the integral
-- Hopf invariant. The second is ordinary suspension to π₁₂(S⁷).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; pos; -_; _·_; _+_; abs; ·DistL+; ·rCancel)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·≡·)
open import StemThree.CyclicCoordinateBound using (modulo-zero-multiple)
open import StemSeven.NoOneSix using (six; parity)
open import StemSeven.SquareTests using (twice; E₅)
open import StemSeven.SixRimInjection using (module W; H)
open import StemSeven.SixSuspensionZero using (first-invariant)
import HopfKernel.WhiteheadSquare as Squares
open Squares.Six using (whitehead-invariant; whitehead-invariant-signed)
import HopfInvariantSection as S

A = π'Gr 10 (S₊∙ 6)
B = π'Gr 11 (S₊∙ 7)
C = DirProd ℤGroup B

half : fst A → ℤ
half a = fst (modulo-zero-multiple 1 (fst H a) (parity a))

abstract
  twice-half : (a : fst A) → half a · pos 2 ≡ fst H a
  twice-half a = snd (modulo-zero-multiple 1 (fst H a) (parity a))

private
  module U = GroupStr (snd A)
  module V = GroupStr (snd B)
  module Z = GroupStr (snd ℤGroup)
  module D = S.Detect H W.E W.square
    (λ z → snotz (sym whitehead-invariant ∙ cong abs z)) W.kernel→multiple
  open IsGroupHom

  cancel : (x y : ℤ) → x · pos 2 ≡ y · pos 2 → x ≡ y
  cancel x y p = ·rCancel (pos 2) x y p (λ z → snotz (cong abs z))

  abstract
    additive : (a b : fst A) → half (a U.· b) ≡ half a + half b
    additive a b = cancel _ _ (twice-half (a U.· b) ∙ pres· (snd H) a b
      ∙ sym (·DistL+ (half a) (half b) (pos 2) ∙ cong₂ _+_ (twice-half a) (twice-half b)))

    positive : Σ[ u ∈ fst A ] ((fst H u ≡ pos 2) × isInKer W.E u)
    positive = choose whitehead-invariant-signed
      where
      choose : (fst H W.square ≡ pos 2) ⊎ (fst H W.square ≡ - pos 2) →
        Σ[ u ∈ fst A ] ((fst H u ≡ pos 2) × isInKer W.E u)
      choose (inl p) = W.square , p , W.square-suspends-to-zero
      choose (inr p) = U.inv W.square , (presinv (snd H) W.square ∙ cong -_ p) ,
        (presinv (snd W.E) W.square ∙ cong V.inv W.square-suspends-to-zero ∙ GroupTheory.inv1g B)

  both : GroupHom A C
  both = (λ a → half a , fst W.E a) ,
    makeIsGroupHom (λ a b → ≡-× (additive a b) (pres· (snd W.E) a b))

  abstract
    mono : isInjective both
    mono a p = D.distinguishes a U.1g (sym (twice-half a) ∙ cong (_· pos 2) (cong fst p))
      (pres1 (snd H)) (cong snd p ∙ sym (pres1 (snd W.E)))

    onto : isSurjective both
    onto (k , b) = T.map (λ { (v , p) →
      (a U.· fst E₅ v) , ≡-× (cancel _ _ (twice-half (a U.· fst E₅ v) ∙ pres· (snd H) a (fst E₅ v)
        ∙ cong₂ _+_ coord (first-invariant v) ∙ Z.·IdR _))
      (pres· (snd W.E) a (fst E₅ v) ∙ cong₂ V._·_ null p ∙ V.·IdL b) })
      (twice (snd six) b)
      where
      a : fst A
      a = k ℤ[ A ]· fst positive
      coord : fst H a ≡ k · pos 2
      coord = homPresℤ· H (fst positive) k ∙ cong (k ℤ[ ℤGroup ]·_) (fst (snd positive))
        ∙ sym (ℤ·≡· k (pos 2))
      null : isInKer W.E a
      null = homPresℤ· W.E (fst positive) k ∙ cong (k ℤ[ B ]·_) (snd (snd positive))
        ∙ rUnitℤ· B k

  bij : BijectionIso A C
  BijectionIso.fun bij = both
  BijectionIso.inj bij = mono
  BijectionIso.surj bij = onto

chart : GroupEquiv A C
chart = BijectionIsoToGroupEquiv bij

formula : (a : fst A) → fst (fst chart) a ≡ (half a , fst W.E a)
formula a = refl

abstract
  double-onto : isSurjective (compGroupHom E₅ W.E)
  double-onto = twice (snd six)
