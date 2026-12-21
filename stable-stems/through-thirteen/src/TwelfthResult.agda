{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthResult where

-- Assemble the two obstructions, propagate the answer through
-- Freudenthal and all sections, and read the first consequence
-- one stem higher.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.Sum.Base as Sum
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInKer)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import SphereSections using (πˢ; sphere≤)
open import TwelfthStem using (module Bounds)
import TripleDetection as D
import TwelfthIntegral as I
import TwelfthWhitehead as W
import WhiteheadReadout as J

module From (extension : D.Extension) where
  abstract
    square : T.∥ W.Witness ∥₁
    square = D.detect extension

    nonzero : Bounds.Nonzero
    nonzero = W.nonzero square

  module Consequences = W.With square
  open Consequences public using (lower-read; upper-read)

  abstract
    base : isContr (π' 26 (S₊∙ 14))
    base = Consequences.vanish I.seven

    stable : (k : ℕ) → isContr (π' (2 + (k + 24)) (S₊∙ (2 + (k + 12))))
    stable k = isOfHLevelRespectEquiv 0 (fst (Stem.stabilize 12 k)) base

    section : (k : ℕ) → isContr (fst (πˢ 12 (sphere≤ (k + 12))))
    section k = isOfHLevelRespectEquiv 0 (fst (Consequences.section k)) I.seven

  module Next where
    module H = J.Higher
    module C = J.TwoCases {H.Z} (first 20)
    abstract
      trivial : (x : fst H.Y) → isInKer H.H x
      trivial x = Sum.rec (λ p → p) (λ q → Empty.rec (nonzero
        (transport (sym J.obstruction) T.∣ x , q ∣₁))) (C.cases (fst H.H x))

      onto : isSurjective H.E
      onto x = H.exact x (trivial x)
