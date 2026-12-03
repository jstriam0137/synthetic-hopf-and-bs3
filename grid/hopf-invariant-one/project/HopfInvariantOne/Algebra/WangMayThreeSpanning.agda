{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMayThreeSpanning where

-- Spanning inside the actual normalized homogeneous cobar group:
-- every cycle represented in May filtration at most three has class
-- zero or h₀ hⱼ². There is no assumption about a spectral sequence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import HopfInvariantOne.Algebra.WangCobarFilteredCycles as Layer
import HopfInvariantOne.Algebra.WangMinimalMayWords as Words
import HopfInvariantOne.Algebra.WangMinimalMayPage as First
import HopfInvariantOne.Algebra.WangMayStandardCycle as Standard

module InDegree (d j : ℕ) (eq : d ≡ Words.degree j) where
  private
    module C = Layer.InDegree d
    module H = C.H
    module M = AbGroupStr (C.A.FirstPagePositive 3 2 .snd)
    module F = First.InDegree d j eq
    module Std = Standard.InDegree d j eq
    actual = C.actual 3
    leading = C.leading 3
  open Std public using (target-cycle; target-raw)
  private
    target-leads = Std.target-leads
    subtract : {X Y : AbGroup ℓ-zero} (f : AbGroupHom X Y) (x y : X .fst) →
      f .fst (AbGroupStr._-_ (X .snd) x y) ≡ AbGroupStr._-_ (Y .snd) (f .fst x) (f .fst y)
    subtract {X} {Y} f x y = IsGroupHom.pres· (f .snd) x (AbGroupStr.-_ (X .snd) y)
      ∙ cong (AbGroupStr._+_ (Y .snd) (f .fst x)) (IsGroupHom.presinv (f .snd) y)

    compare : (x : C.K.Cycles 3 .fst) → leading .fst x ≡ leading .fst target-cycle
      → actual .fst x ≡ actual .fst target-cycle
    compare x same = GroupTheory.·CancelR (AbGroup→Group H.Homology) (H.Hg.- (actual .fst target-cycle))
      (sym (subtract actual x target-cycle) ∙ C.Step.lower-zero 2 C.weight-two difference graded-zero
        ∙ sym (H.Hg.+InvR (actual .fst target-cycle)))
      where
      difference = C.K.Zg._-_ 3 x target-cycle
      graded-zero = subtract leading x target-cycle ∙ cong (λ a → a M.- leading .fst target-cycle) same
        ∙ M.+InvR (leading .fst target-cycle)

  classify : (x : C.K.Cycles 3 .fst) → (actual .fst x ≡ H.Hg.0g) ⊎ (actual .fst x ≡ actual .fst target-cycle)
  classify x = choose (invEq (F.equivalence .fst) (leading .fst x)) (secEq (F.equivalence .fst) (leading .fst x))
    where
    choose : (b : Bool) → F.equivalence .fst .fst b ≡ leading .fst x
      → (actual .fst x ≡ H.Hg.0g) ⊎ (actual .fst x ≡ actual .fst target-cycle)
    choose false e = inl (C.Step.lower-zero 2 C.weight-two x (sym e ∙ IsGroupHom.pres1 (F.equivalence .snd)))
    choose true e = inr (compare x (sym e ∙ target-leads))

