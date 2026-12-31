{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenMuInputs where

-- Normalize the raised μ-bracket. Its last entry has order two in
-- the seventh stem, so it is 120 times the chosen Hopf generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import LowProducts using (η)
open import SuspensionComposition using (iterate; raise)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (suspended-degree-class)
open import HigherStems.Ninth using (left; middle; right; module Bracket)
open import ThreeByThree using (Period)
import HigherStems.Toda as Toda
import StableTodaLift
import TernaryEndpoints
import MooreToda
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)

d = degree 16 2
t = degree 16 120
g = t ∘∙ σ 8
post-eta = η 13
module Mu = Toda.Bracket post-eta d g
module Inv = GroupStr (snd (Stem.G 9 5))
up = iterate 19 10 5

private
  module A = StableTodaLift.Raise left middle right
  module M = TernaryEndpoints.Change (raise 11 10 5 left) post-eta
    (raise 11 11 5 middle) d (raise 18 11 5 right) g
  module P = MooreToda.Projection
  S = Stem.G 7 8
  E = iterate 19 12 4
  y = fst (fst (Stem.step 7 3)) (fst (fst (Stem.step 7 2)) (fst (fst (seventh-stem 2)) (1 , tt)))
  R : fst S
  R = ∣ σ 8 ∣₂
  step : (n : ℕ) → fst (π'Gr n (S₊∙ (suc n))) → fst (π'Gr (suc n) (S₊∙ (suc (suc n))))
  step n = fst (suspMapπ'Hom {A = S₊∙ (suc n)} n)
  abstract
    degree-five : ∣ raise 11 11 5 middle ∣₂ ≡ ∣ d ∣₂
    degree-five = cong (step 15) (cong (step 14) (cong (step 13) (cong (step 12)
      (suspended-degree-class 11 2) ∙ suspended-degree-class 12 2) ∙ suspended-degree-class 13 2)
      ∙ suspended-degree-class 14 2) ∙ suspended-degree-class 15 2

    raised : ∣ raise 18 11 5 right ∣₂ ≡ ∣ g ∣₂
    raised = cong (fst E) (sym (P.midpoint ∙ cong ∣_∣₂ (Pre.With.to-normal right)))
      ∙ homPresℤ· E y (pos 120)
      ∙ cong (pos 120 ℤ[ S ]·_) (cong (fst (iterate 17 10 6)) (seventh-stem-at-one 2))
      ∙ sym (target-degree (σ 7) 120)

abstract
  half : ∣ g ∣₂ ≡ pos 120 ℤ[ S ]· R
  half = target-degree (σ 7) 120

  period : Period 2 S ∣ g ∣₂
  period = cong (pos 2 ℤ[ S ]·_) half ∙ sym (multiply S R 2 120)
    ∙ Chart.period 239 S (seventh-stem 8) R

  tail : ∣ d ∘∙ g ∣₂ ≡ 1π' 24
  tail = cong (fst (π'∘∙Hom 23 d)) (sym raised)
    ∙ target-degree (raise 18 11 4 right) 2 ∙ cong (pos 2 ℤ[ S ]·_) raised ∙ period

  lifted : (x : fst (Stem.G 9 0)) → Bracket.Member x → Mu.Member (Inv.inv (fst up x))
  lifted x b = M.send refl degree-five raised _ (A.odd 2 x b)
