{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaProductTest where

-- The unstable product may be tested with any class of π₁₆(S⁹)
-- on which postcomposition with α₁(6) is nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.HopfPrimary using (σ)
open import StemSeven.FromThree using (S)
open import StemSeven.SixKernel using (E)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import TenthSuspensions using (A)
open import TenthDescent using (E₆)
open import BetaTriple using (post)
open import BetaResidue using (G; residue)
import BetaResidue as R
import BetaSeven as Seven
open import Cubical.Foundations.Equiv using (invEq)

private
  module C = Chart 239 G (seventh-stem 0)

Exponent = (z : fst (A 6)) → isInKer E₆ z → pos 3 ℤ[ A 6 ]· z ≡ 1π' 16
Live = ¬ (residue ≡ 1π' 16)

abstract
  product : (x : fst G) → ¬ isInKer post x → ¬ isInKer post ∣ σ 0 ∣₂
  product x nz h = nz (cong (fst post) (sym (C.generates x))
    ∙ homPresℤ· post C.generator (pos n)
    ∙ cong (pos n ℤ[ A 6 ]·_) (cong (fst post) (seventh-stem-at-one 0) ∙ h)
    ∙ rUnitℤ· (A 6) (pos n))
    where
    open import Cubical.Data.Nat.Base using (ℕ)
    n : ℕ
    n = fst (invEq (fst (seventh-stem 0)) x)

  detects : Exponent → Live → (g : fst S) → ¬ isInKer post (fst E g) → ¬ (Seven.β₁ ≡ 1π' 17)
  detects e live g nz = R.detects e live (product (fst E g) nz)
