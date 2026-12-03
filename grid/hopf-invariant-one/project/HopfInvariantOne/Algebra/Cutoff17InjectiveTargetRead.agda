{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17InjectiveTargetRead where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInjective)
import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.Cutoff17TargetUnique as Unique
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang

private module T = Wang.At 0 using (Target; expected)
module From (G : AbGroup ℓ-zero) (ρ : AbGroupHom G T.Target) (injects : isInjective ρ) where
  abstract
    reads : (x : G .fst) → (x ≡ AbGroupStr.0g (G .snd) → Empty.⊥) → ρ .fst x ≡ T.expected
    reads x nz = Unique.nonzero-is-expected (ρ .fst x) (λ eq → nz (injects x eq))
