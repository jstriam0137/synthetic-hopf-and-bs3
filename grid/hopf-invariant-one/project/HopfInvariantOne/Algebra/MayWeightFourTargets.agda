{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayWeightFourTargets where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Data.Nat.Base using (ℕ)
import HopfInvariantOne.Algebra.MayWeightFourData as Data
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MayWeightFourDifference as Difference
import HopfInvariantOne.Algebra.MayOneStepBoundary as One

module Construction (d : ℕ) where
  private
    module F = May.InDegree.Filtration d using (Filtered)
    module A = May.InDegree.Associated d using (Gr; module Quotient)
    module H = May.InDegree.Associated.Cohomology d 4 3 using (Cycles; Homology; class; classHom; module Zg; module Hg)
    module Q = E₂.InDegree.Page d 3 2 using (Cycles; Homology; class; classHom; module Zg; module Hg)
    module Z = AbGroupStr (F.Filtered 4 4 .snd)
  open Data.Construction d public
  open Difference.Construction d public using (difference; value-difference)
  no-low-primitive : (a : Target) → ¬ (value a ≡ Q.Hg.0g) → (Σ[ b ∈ F.Filtered 5 3 .fst ] BG.d d 3 .fst (b .fst) ≡ cochain a .fst) → ⊥
  no-low-primitive a nonzero (b , path) = nonzero (One.Construction.From.second-zero d 3 2 b (cochain a) path
    (top a) (represents a) (cycle a) (leads a))
