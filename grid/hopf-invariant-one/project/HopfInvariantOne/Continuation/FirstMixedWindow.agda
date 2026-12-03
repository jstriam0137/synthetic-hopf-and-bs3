{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FirstMixedWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+-cancelʳ; splitℕ-≤; <-weaken)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm; isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Diff
import HopfInvariantOne.Geometry.BoundedConvolutionSixComparison as Bounded

module Range (b c w : ℕ) (fits : w ≤ b) where
  u = b + (7 + c)
  room : w ≤ u
  room = ≤-trans fits ((7 + c) , +-comm (7 + c) b)
  module B = Bounded.Window u w room using (upper; descending)
  floor = (7 + b) + (6 + c)

  all : (P : ℕ → Type₀) → ((d : ℕ) → d ≤ floor → P d) →
    ((r : ℕ) → r ≤ w → P ((7 + b) + ((6 + c) + r))) →
    (d : ℕ) → d ≤ B.upper 1 → P d
  all P low high d bound with splitℕ-≤ floor d
  ... | inr below = low d (<-weaken below)
  ... | inl (r , eq) = subst P degree (high r excess)
    where
    normalize : (7 + b) + ((6 + c) + r) ≡ r + floor
    normalize = solveℕ!
    ceiling : B.upper 1 ≡ w + floor
    ceiling = solveℕ!
    degree : (7 + b) + ((6 + c) + r) ≡ d
    degree = normalize ∙ eq
    excess : r ≤ w
    excess = ≤-+-cancelʳ {k = floor} (subst2 _≤_ (sym eq)
      ceiling bound)

module Exact {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Z) (d : ℕ) where
  private module D = Diff.Differential f g ℤ/2 d using (module E; module Q; module L; differential)
  from-kills : Kills f d → (z : coHomRed (suc d) ℤ/2 D.Q.Cofiber) →
    isInKer D.L.E⁺.quotient-pullback z → isInIm D.differential z
  from-kills kill z ker = PT.rec PT.squash₁
    (λ { (v , e) → PT.map (λ { (a , p) → a , cong (D.L.connecting .fst) p ∙ e }) (onto v) })
    (D.L.kernel-quotient-image-connecting z ker)
    where
    onto : isSurjective D.E.quotient-pullback
    onto = D.E.zero-restriction-surjective-quotient kill
