{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyHighRise where

-- Twenty-four suspensions preserve the sign. Keep all three comparison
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
open import SuspensionOffsets using (later)
open import SuspensionThrough using (from-below)
import TodaCongruence as C
import StableTodaLift
open ST using (∣_∣₂)

up = iterate 41 21 24
ν₄₆ = raise 6 3 42 ν₄
η₄₉ = raise 3 2 46 η₃

module At (g : S₊∙ 18 →∙ S₊∙ 3) where
  h = raise 17 2 23 g
  module B = Toda.Bracket (ν 17) (η 22) h
  module T = Toda.Bracket ν₄₆ η₄₉ (raise 17 2 47 g)
  private
    module R = StableTodaLift.Raise (ν 17) (η 22) h
    a = raise 24 21 24 (ν 17)
    b = raise 25 24 24 (η 22)
    c = raise 40 25 24 h
    abstract
      left : a ≡ ν₄₆
      left = I.Maps.unpack 48 45 a ν₄₆ (sym (later 3 17 24 (ν 0)) ∙ from-below 3 41 ν₄)
      mid : b ≡ η₄₉
      mid = I.Maps.unpack 49 48 b η₄₉ (sym (later 1 22 24 η₃) ∙ later 1 0 46 η₃)
      last : c ≡ raise 17 2 47 g
      last = sym (I.Maps.unpack 64 49 _ _ (I.combine 17 2 23 24 g))

  abstract
    member : (v : B.Classes) → B.Member v → T.Member (fst up v)
    member v p = C.At.respects a ν₄₆ b η₄₉ c (raise 17 2 47 g)
      (cong ∣_∣₂ left) (cong ∣_∣₂ mid) (cong ∣_∣₂ last)
      (fst up v) (R.even 12 v p)
