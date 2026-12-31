{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthEntry where

-- The involution on S³ stabilizes to ηκ. Keep the representative
-- variable, so that later track selections descend through π₁₈(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import StableStems.Range using (module Stem)
open import LowProducts using (η)
open import SuspensionComposition using (iterate; raise; module Post)
open import SuspensionThrough using (split)
open import ReadSuspensions using (on-map)
open import FifteenFifthInclusion public using (x)
open import KappaSeven using (κ₇)
open import TwentyHalfProduct using (κη)
import TwentyHalfProduct
import IndexedSuspensions as I
import SeventeenEtaKappa
import KappaStabilization
import FourteenBinary
import FifteenEta
open ST using (∣_∣₂)

private
  abstract
    base : fst (iterate 17 2 14) x ≡ FifteenEta.ηκ
    base = I.Classes.unpack 31 16 _ _ (split 17 2 4 10 x)
      ∙ cong (fst (iterate 21 6 10)) (SeventeenEtaKappa.four ∙ sym (Post.natural 20 6 5 (η 3) 1 κ₇))
      ∙ Post.natural 20 6 5 (η 3) 11 κ₇
      ∙ cong (fst FifteenEta.product) KappaStabilization.stabilizes ∙ FourteenBinary.eta

abstract
  marked : fst (iterate 17 2 43) x ≡ κη
  marked = I.Classes.unpack 60 45 _ _ (split 17 2 14 29 x)
    ∙ cong (fst (iterate 31 16 29)) base
    ∙ sym (I.Classes.unpack 60 45 _ _ (I.through 15 0 29 FifteenEta.ηκ))
    ∙ sym TwentyHalfProduct.marked

  on-representative : (g : S₊∙ 18 →∙ S₊∙ 3) → ∣ g ∣₂ ≡ x →
    ∣ raise 17 2 43 g ∣₂ ≡ κη
  on-representative g t = sym (on-map 17 2 43 g) ∙ cong (fst (iterate 17 2 43)) t ∙ marked
