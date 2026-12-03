{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TerminalWindowComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.ExactCouple.FiniteWindow as W
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.Cutoff17DetectedTarget as Compare
import HopfInvariantOne.Algebra.DetectedWindowLayer as Layer
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops

module At (w : W.SecondaryWindow ℓ-zero) where
  private
    module F = W.SecondaryWindow w
    module C = HC.ShortComplex F.target
    module D = W.Construction w
  module With (read : AbGroupHom C.Middle ℤ/2)
    (faithful : (x y : C.Middle .fst) → read .fst x ≡ read .fst y → x ≡ y)
    (zero : (x : C.Incoming .fst) → C.incoming .fst x ≡ D.TH.Mg.0g) where
    private
      module M = Compare.At F.target read faithful zero using (coordinate; target-map; on-cycle; reflects; to-named; on-one)
      module K = Layer.At.Zero w zero using (detects)
    open M public
    module On (X : Type₀) (cl : X → F.C .fst) (P : X → Type₀)
      (boundary : (z : X) → P z → ¬ (F.layer .fst (cl z) ≡ D.TH.Mg.0g)) where
      layer-class : X → D.TH.Homology .fst
      layer-class z = D.TH.class (D.layer-cycle (cl z))
      abstract
        detected-nonzero : (z : X) → P z → ¬ (layer-class z ≡ D.TH.Hg.0g)
        detected-nonzero z p = K.detects (cl z) (boundary z p)
        detected-to-named : (z : X) → P z → target-map .fst (layer-class z) ≡ Ops.At.expected 0
        detected-to-named z p = to-named (layer-class z) (detected-nonzero z p)
