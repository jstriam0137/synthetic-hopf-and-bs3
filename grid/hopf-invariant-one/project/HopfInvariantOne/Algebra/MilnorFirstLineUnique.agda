{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorFirstLineUnique where

-- User-facing first-line corollary. One can identify the image of a
-- geometrically detected nonzero class without choosing coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MilnorProjection as P
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H
import HopfInvariantOne.Algebra.MilnorFirstLinePower as Power

private
  identify : (A : Type₀) (base h : A) (e : Bool ≃ A)
    → e .fst false ≡ base → e .fst true ≡ h → (x : A) → (x ≡ base → ⊥) → x ≡ h
  identify A base h e z o x ne = read (invEq e x) (secEq e x)
    where
    read : (b : Bool) → e .fst b ≡ x → x ≡ h
    read false equal = Empty.rec (ne (sym equal ∙ z))
    read true equal = sym equal ∙ o

abstract
  nonzero-is-h : (m : ℕ) (x : BG.CohomologyPositive (P.twoPower m) 0 .fst)
    → (x ≡ H.H.Hg.0g m → ⊥) → x ≡ H.class m
  nonzero-is-h m = identify (BG.CohomologyPositive (P.twoPower m) 0 .fst) (H.H.Hg.0g m) (H.class m)
    (Power.Construction.equivalence m .fst) (Power.Construction.zero-element m) (Power.Construction.generator m)
