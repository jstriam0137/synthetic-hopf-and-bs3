{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthRise where

-- Forty suspensions preserve the sign. Keep all three comparison
-- paths on the maps so no large suspension tower must be unfolded.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import SuspensionComposition using (S; raise; iterate)
open import LowProducts using (ν; η)
open import SuspendedEtaChain using (η₃)
open import HopfWitnesses using () renaming (ν to ν₄)
import HigherStems.Toda as Toda
import IndexedSuspensions as I
import TodaCongruence as C
import StableTodaLift
open ST using (∣_∣₂)

up = iterate 25 5 40
ν₄₆ = raise 6 3 42 ν₄
η₄₉ = raise 3 2 46 η₃

module At (g : S₊∙ 18 →∙ S₊∙ 3) where
  h = raise 17 2 7 g
  module B = Toda.Bracket (ν 1) (η 6) h
  module T = Toda.Bracket ν₄₆ η₄₉ (raise 17 2 47 g)
  private
    module R = StableTodaLift.Raise (ν 1) (η 6) h
    a = raise 8 5 40 (ν 1)
    b = raise 9 8 40 (η 6)
    c = raise 24 9 40 h
    abstract
      left : a ≡ ν₄₆
      left = sym (I.Maps.unpack 48 45 _ _ (I.combine 6 3 2 40 ν₄))
      mid : b ≡ η₄₉
      mid = sym (I.Maps.unpack 49 48 _ _ (I.combine 3 2 6 40 η₃))
      last : c ≡ raise 17 2 47 g
      last = sym (I.Maps.unpack 64 49 _ _ (I.combine 17 2 7 40 g))

  abstract
    member : (v : B.Classes) → B.Member v → T.Member (fst up v)
    member v p = C.At.respects a ν₄₆ b η₄₉ c (raise 17 2 47 g)
      (cong ∣_∣₂ left) (cong ∣_∣₂ mid) (cong ∣_∣₂ last)
      (fst up v) (R.even 20 v p)
