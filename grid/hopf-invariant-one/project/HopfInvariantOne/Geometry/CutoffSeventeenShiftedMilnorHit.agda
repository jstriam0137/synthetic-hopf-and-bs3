{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CutoffSeventeenShiftedMilnorHit where

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.Degree17DetectedWindowFromTwelve as Terminal
import HopfInvariantOne.Comparison.Homology as Hom
import HopfInvariantOne.Geometry.CutoffSeventeenShiftedWindow as Compare
import HopfInvariantOne.Geometry.CutoffSeventeenShiftedDifferentialSquare as Square
import HopfInvariantOne.Geometry.Degree17BaseAtCutoff as Base
import HopfInvariantOne.Algebra.DifferentialEquivalenceTransfer as Transfer
import HopfInvariantOne.Algebra.WangBigradedOperations as O
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r) (o : Terminal.At.Terminal r s) (hit : Base.At.N.Witness r s o) where
  private
    module B = Base.At.N.Detected r s o PT.∣ hit ∣₁ using (source; target)
    module P = Compare.At.With.W.P r s (o .fst) using (source; target; geometric-d₂)
    module Q = Compare.At.With.W.S r s (o .fst) using (source; target; geometric-d₂)
    module N = Compare.At.With.Homology r s (o .fst) using (source; target)
    module Nat = Square.At.With.Homology r s (o .fst) using (point)
  module Shifted where
    open Q public using (geometric-d₂)
    module Differential where
      module SH = Hom.Construction Q.source using (Homology)
      module TH = Hom.Construction Q.target using (Homology)
  private
    module From = Transfer.At {S = Hom.Construction.Homology P.source} {T = Hom.Construction.Homology P.target}
      {S′ = Shifted.Differential.SH.Homology} {T′ = Shifted.Differential.TH.Homology} {A = O.At.Source 0} {B = O.At.Target 0}
      P.geometric-d₂ Shifted.geometric-d₂ N.source N.target Nat.point
      B.source B.target (H.class 4) (O.At.expected 0) (hit .fst) (hit .snd .fst) (hit .snd .snd)
      using (source; target; value) renaming (generator to h₄; reads to source-generator)
  open From public

module Actual (result : Base.Result) = At (result .fst) (result .snd .fst) (result .snd .snd .fst) (result .snd .snd .snd)
  using (source; target; h₄; source-generator; value; module Shifted)
