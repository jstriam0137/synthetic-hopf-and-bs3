{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenMuSigma where

-- H₃ detects μ₃σ₁₂ by σ‴σ₁₂. Suspending its proposed detector gives
-- 30 times the marked class on S⁶ whose sixfold multiple is nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StablePrecomposition using (module StableRight)
open import HopfLiftDesuspension using (suspend-composite-at)
open import FourteenOddDouble using (A₆; E₅)
open import FourteenthSixAxis using (axis)
open import UnstableClient using (thirteen-six)
open import ThirdJamesMark using (module L)
open import JamesTest using (James; Agreement)
open import MuClassification using (Candidate; module Candidate; james-value)
import NineGeometric as Geo
import CyclicInvolutionMatch
import UnstableFiveMono
import FourteenSixComplete as Mark
import FourteenFifthBounds as Bound
open ST using (∣_∣₂)
open IsGroupHom

G = π'Gr 18 (S₊∙ 3)
y = ST.map (_∘∙ σ 3) Geo.target

private
  U = π'Gr 11 (S₊∙ 5)
  V = π'Gr 12 (S₊∙ 6)
  E = suspMapπ'Hom {A = S₊∙ 5} 11
  module C = Chart 59 V thirteen-six using (generator; period)
  pre = StableRight.precompose 7 4 (σ 4) (S₊∙ 6)
  b = pos 6 ℤ[ A₆ ]· axis
  z = pos 30 ℤ[ V ]· C.generator

  abstract
    natural : (x : fst U) → fst E₅ (ST.map (_∘∙ σ 3) x) ≡ fst pre (fst E x)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (suspend-composite-at 11 18 u (σ 3))

    thirty : ¬ Period 30 A₆ axis
    thirty t = Mark.six (sym (snd (inverse 2 5 1 2 refl) A₆ b
      (sym (multiply A₆ axis 2 6) ∙ Bound.six axis))
      ∙ GroupStr.·IdR (snd A₆) _ ∙ sym (multiply A₆ axis 5 6) ∙ t)

    test : ¬ (z ≡ 1π' 13)
    test t = thirty (sym (homPresℤ· pre C.generator (pos 30)) ∙ cong (fst pre) t ∙ pres1 (snd pre))

    rise : fst E Geo.target ≡ z
    rise = CyclicInvolutionMatch.At.unique 59 thirteen-six 30 refl (fst E Geo.target) z
      (send {n = 2} E Geo.target Geo.twice)
      (sym (multiply V C.generator 2 30) ∙ C.period C.generator)
      (λ p → Geo.nonzero (UnstableFiveMono.injective _ p)) test

abstract
  value : fst E₅ y ≡ pos 30 ℤ[ A₆ ]· axis
  value = natural Geo.target ∙ cong (fst pre) rise ∙ homPresℤ· pre C.generator (pos 30)

  nonzero : ¬ (y ≡ 1π' 19)
  nonzero t = thirty (sym value ∙ cong (fst E₅) t ∙ pres1 (snd E₅))

module With (c : Candidate) where
  x = ∣ Candidate.μ₃ c ∘∙ σ 3 ∣₂
  abstract
    period : Period 2 G x
    period = send {n = 2} (StableRight.precompose 7 3 (σ 3) (S₊∙ 3)) ∣ Candidate.μ₃ c ∣₂
      (Candidate.twice c)

    read : (h : James) → Agreement h → fst (L.H h 17) x ≡ y
    read h p = L.Right.natural 17 10 (σ 2) h ∣ Candidate.μ₃ c ∣₂
      ∙ cong (ST.map (_∘∙ σ 3)) (james-value h p c)
