{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdCobarSpan where

-- Every homogeneous Milnor cobar class at (3,1+2^k), k≥5, is
-- zero or the explicit standard filtered cocycle. The May descent is
-- by cocycle representatives and preserves their actual cobar classes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.WangHigherWeights as High
import HopfInvariantOne.Algebra.WangMayThreeSpanning as Std
import HopfInvariantOne.Algebra.WangHigherWeightDescent as Move
import HopfInvariantOne.Algebra.WangCobarFilteredCycles as Layers

module At (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  private
    module C = Layers.InDegree d
    module D = Move.At d
    module H = C.H
    module V = High.At d r degree
    module S = Std.InDegree d (4 + r) degree
  standard = C.actual 3 .fst S.target-cycle
  Result = λ (x : H.Homology .fst) → PT.∥ (x ≡ H.Hg.0g) ⊎ (x ≡ standard) ∥₁
  private
    transfer : {x y : H.Homology .fst} → x ≡ y → Result y → Result x
    transfer h = PT.map λ { (inl z) → inl (h ∙ z) ; (inr e) → inr (h ∙ e) }
    above : (q : ℕ) (x : C.K.Cycles (3 + q) .fst) → Result (C.actual (3 + q) .fst x)
    above zero x = PT.∣ S.classify x ∣₁
    above (suc q) x = PT.rec PT.squash₁
      (λ { (y , eq) → transfer eq (above q y) })
      (D.Reduce.lower (2 + q) x (V.Above.vanish q (D.Reduce.leading-class (2 + q) x)))
    reduce : (w : ℕ) (x : C.K.Cycles w .fst) → Result (C.actual w .fst x)
    reduce zero x = PT.∣ inl (C.weight-zero x) ∣₁
    reduce 1 x = PT.∣ inl (C.weight-one x) ∣₁
    reduce 2 x = PT.∣ inl (C.weight-two x) ∣₁
    reduce (suc (suc (suc q))) x = above q x
  spans : (x : H.Homology .fst) → Result x
  spans x = PT.rec PT.squash₁ (λ { (z , eq) → let y = D.at-cutoff z in transfer (sym (y .snd ∙ eq)) (reduce d (y .fst)) })
    (H.class-surjective x)
