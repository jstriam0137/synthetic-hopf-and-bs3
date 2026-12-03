{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.DetectedWindowLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.ExactCouple.FiniteWindow as W
import HopfInvariantOne.Algebra.OneDimensionalDetection as One

module At (window : W.SecondaryWindow ℓ-zero) where
  private
    module F = W.SecondaryWindow window
    module D = W.Construction window
    module C = H.ShortComplex F.target
  module Zero (zero : (x : C.Incoming .fst) → C.incoming .fst x ≡ AbGroupStr.0g (C.Middle .snd)) where
    private module N = One.NoBoundaries F.target zero
    abstract
      detects : (z : F.C .fst) → ¬ (F.layer .fst z ≡ D.TH.Mg.0g) → ¬ (D.TH.class (D.layer-cycle z) ≡ D.TH.Hg.0g)
      detects z nz eq = nz (cong fst (N.faithful (D.layer-cycle z) eq))
