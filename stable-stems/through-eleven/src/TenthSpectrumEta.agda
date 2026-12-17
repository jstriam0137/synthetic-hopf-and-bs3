{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthSpectrumEta where

-- The marked product μη in every section retaining degree ten.
-- Read the outer class on S¹² and the inner class one suspension
-- below its target S²¹, as in the composition pairing.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableStems.Range using (module Stem)
open import SpectrumPairings using (module Pair; read; read-class)
open import SpectrumCharts using (G; from-base; first; first-at-one)
open SpectrumCharts.Products using (image)
open import MuClassification using (Candidate)
import NineClassification as Nine
import LowProducts as P
import MuProduct as M
import TenthMarks as Marks
import MarkedNullHopf as Hopf

module At (k : ℕ) where
  module Pairing = Pair 19 20 (S₊∙ 12) (read 9 (1 + k) 1) (read 1 (9 + k) 17)
    (from-base 10 k)
  open Pairing public using (product; by-left; by-right; agrees)

  μ : Candidate → fst (G 9 (1 + k))
  μ c = image 9 (1 + k) (Nine.μ c)

  η : fst (G 1 (9 + k))
  η = fst (fst (first (9 + k))) (1 , tt)

  abstract
    action : (x : fst M.Nine) → product (image 9 (1 + k) x) η ≡ image 10 k (fst M.right x)
    action = ST.elim (λ _ → isProp→isSet (GroupStr.is-set (snd (G 10 k)) _ _)) λ f →
      Pairing.evaluate (image 9 (1 + k) ST.∣ f ∣₂) η (Stem.suspend 9 f 1) (P.η 17)
        (read-class 9 (1 + k) 1 f)
        (cong (fst (fst (read 1 (9 + k) 17))) (first-at-one (9 + k))
          ∙ read-class 1 (9 + k) 17 (P.η 0))

    μ·η : (c : Candidate) → product (μ c) η ≡ image 10 k Marks.μη
    μ·η c = action (Nine.μ c) ∙ cong (image 10 k) (sym (Hopf.Eta.computes c))
