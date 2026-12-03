{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MaySaturatedCoordinate where

-- A compact opaque E₂ coordinate and its two tests on an actual
-- ordered class. Hide the large direct-sum differential calculations
-- from downstream concrete color comparisons.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.AtomicEndpointScores as W
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MayAtomicClassCycles as Word
import HopfInvariantOne.Algebra.MayEndpointDetection as Detector
import HopfInvariantOne.Algebra.ScalarHomologyFunctional as Descend

module Construction (d p n : ℕ) (f : ℕ → ℕ) (bit : (i : ℕ) → f i ≤ 1) where
  private
    u = suc n
    v = suc u
    complex = E₂.InDegree.complex d p n
    module E = E₂.InDegree.Page d p n
    test = Detector.Construction.read d p n f bit
    vanish = Detector.Construction.kills-boundaries d p n f bit
    sat = W.Construction.Saturated d f bit v
    count = W.Construction.count d f bit v
  abstract
    coordinate : AbGroupHom E.Homology AC.Scalars
    coordinate = Descend.Construction.quotient complex test vanish
    included : (c : Word.Construction.Checked d p u) (z : E.Cycles .fst)
      → z .fst ≡ Word.Construction.class d p u c → sat (count (c .fst))
      → coordinate .fst (E.class z) ≡ true
    included c z zz fs = Descend.Construction.on-class complex test vanish z ∙ cong (test .fst) zz ∙ Detector.Construction.detects d p n f bit c fs
    excluded : (c : Word.Construction.Checked d p u) (z : E.Cycles .fst)
      → z .fst ≡ Word.Construction.class d p u c → ¬ sat (count (c .fst))
      → coordinate .fst (E.class z) ≡ false
    excluded c z zz fs = Descend.Construction.on-class complex test vanish z ∙ cong (test .fst) zz ∙ Detector.Construction.misses d p n f bit c fs
