{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductDepth where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NormalizedBarWordCut as Cuts
import HopfInvariantOne.Continuation.ProductWordDiagonal as Word

module At (range : G.Cutoffs) where
  private module W = Cuts.In range using (Cuts; module Depth; module Advance)
  private module C = Word.At range using (cut)

  module Depth (q : ℕ) where
    private module D = W.Depth q
    abstract
      first : D.first ≡ C.cut 1 q
      first = funExt λ i → funExt λ j → D.first-step i j
      second : D.second ≡ C.cut 2 q
      second = funExt λ i → funExt λ j → D.second-step i j ∙ cong (λ prior → W.Advance.hom 1 q prior i j) first
      third : D.third ≡ C.cut 3 q
      third = funExt λ i → funExt λ j → D.third-step i j ∙ cong (λ prior → W.Advance.hom 2 q prior i j) second
      fourth : D.fourth ≡ C.cut 4 q
      fourth = funExt λ i → funExt λ j → D.fourth-step i j ∙ cong (λ prior → W.Advance.hom 3 q prior i j) third

