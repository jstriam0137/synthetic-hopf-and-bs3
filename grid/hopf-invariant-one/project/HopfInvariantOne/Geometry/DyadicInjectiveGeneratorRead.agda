{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DyadicInjectiveGeneratorRead where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Milnor
import HopfInvariantOne.Algebra.MilnorFirstLineUnique as First
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source

module At (b w : ℕ) (room : w ≤ suc b) (j : ℕ) (ok : P.twoPower j ≤ w) (tail : Source.Window.Continuation b w room) where
  private module S = Source.Window.In.Actual b w room j ok tail using (E₂; equivalence; generator; reads)
  nonzero : S.generator ≡ AbGroupStr.0g (S.E₂ .snd) → Empty.⊥
  nonzero p = Milnor.class-nonzero j (sym S.reads ∙ cong (S.equivalence .fst .fst) p ∙ IsGroupHom.pres1 (S.equivalence .snd))
  module From (ρ : AbGroupHom S.E₂ (Milnor.H.Homology j)) (injects : isInjective ρ) where
    abstract
      reads : ρ .fst S.generator ≡ Milnor.class j
      reads = First.nonzero-is-h j (ρ .fst S.generator) (λ p → nonzero (injects S.generator p))
