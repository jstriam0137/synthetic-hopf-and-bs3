{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenRimColumn where

-- The suspension kernel on S¹⁴ injects into the Hopf target.
-- First bound the intersection by twelve-fold multiples. They
-- vanish by W₁₄η² = 0 and η²η = 12ν.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
open import SixteenRimDouble
open import LowProducts using (ν; η²·η; module η²η; module StableRight)
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import FifteenUpperKernel using (module Fourteen) renaming (E₁₄ to E₁₄′)
open IsGroupHom

F = Stem.G 3 22
d = D₁₄.attaching
module U = Chart 23 F (third-stem 22)
module V = GroupStr (snd A₁₄)

abstract
  mark : fst d U.generator ≡ wν
  mark = cong (fst d) (third-stem-at-one 22)

  kernel : (x : fst A₁₄) → isInKer E₁₄ x → isInIm d x
  kernel = D₁₄.preimage (10 , refl) (9 , refl)

import EvenCyclicBoundary
module Boundary = EvenCyclicBoundary.At (π'-comm 28 {A = S₊∙ 14})
  (π'-comm 26 {A = S₊∙ 25}) d E₁₄ H₁₄ 22 12 refl
  (third-stem 22) (third-stem 20) wν mark D₁₄.killed kernel twice
  using (module Given; detects; invisible; powers; residual; two)
open Boundary public using (powers; detects; invisible; two; residual)

module At (mono : isInjective E₁₄′) where
  private
    pre = StableRight.precompose 1 26 (η²η.right 22) (S₊∙ 14)
    u₂ = ∣ η²η.left 22 ∣₂
  abstract
    period : Period 12 A₁₄ wν
    period = cong (pos 12 ℤ[ A₁₄ ]·_) (sym mark) ∙ sym (homPresℤ· d U.generator (pos 12))
      ∙ cong (fst d) (cong (pos 12 ℤ[ F ]·_) (third-stem-at-one 22) ∙ sym (η²·η 22))
      ∙ cong ∣_∣₂ (sym (∘∙-assoc Fourteen.J.W.w (η²η.left 22) (η²η.right 22)))
      ∙ cong (fst pre) (mono (fst Fourteen.Current.attaching u₂) (Fourteen.Current.killed u₂)) ∙ pres1 (snd pre)

  open Boundary.Given period public using (all; joint)
