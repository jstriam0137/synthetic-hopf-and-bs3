{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenRimCharts where

-- The corrected attaching class accounts for a single C₈ in every
-- dimension from thirteen through fifteen. Reinstating the full
-- Hopf target on S¹⁶ adds C₂₄. Keep the stable odd summand visible.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import EighteenRimSplitting public
open import EighteenUpperColumns using (A₁₆)
open import EighteenRimPeriod using (Marked)
open import EighteenSixteenSection using (Section)
open import EighteenBinaryBounds using (A)
import EighteenRimPeriod as Rim
import EighteenSixteenSection as Low

private
  abstract
    solve : (B : Type₀) → ((v : fst A₁₆) → Marked v → Section → B) → T.∥ B ∥₁
    solve B f = T.map2 (λ { (v , t) s → f v t s }) Rim.exists Low.exists

abstract
  thirty-one-thirteen : T.∥ GroupEquiv Lower (A 13) ∥₁
  thirty-one-thirteen = solve (GroupEquiv Lower (A 13)) With.on₁₃

  thirty-two-fourteen : T.∥ GroupEquiv Lower (A 14) ∥₁
  thirty-two-fourteen = solve (GroupEquiv Lower (A 14)) With.on₁₄

  thirty-three-fifteen : T.∥ GroupEquiv Lower (A 15) ∥₁
  thirty-three-fifteen = solve (GroupEquiv Lower (A 15)) With.on₁₅

  thirty-four-sixteen : T.∥ GroupEquiv Upper A₁₆ ∥₁
  thirty-four-sixteen = solve (GroupEquiv Upper A₁₆) With.on₁₆
