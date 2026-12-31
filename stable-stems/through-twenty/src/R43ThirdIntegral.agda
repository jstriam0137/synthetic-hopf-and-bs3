{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43ThirdIntegral where

-- On an integral letter use first after second for the third square.
-- With this convention C(s) also contracts P(U(s)) definitionally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
open import PointwiseAdem using (E)
import FirstSquareAt as First

open import R43IntegralTriangles using
  (module D52; module D55; module D57; module D59; module D60;
   P; Q; R; L; U; zero; square52; square55; link)
import SecondaryReduction as F
open F using (module Δ)

J₀ : (s : typ D52.Z) → P (U s) ≡ 0ₖ 58
J₀ s = cong D57.first (square52 s) ∙ First.Pair.twice 54 (Sq⁺ 52 4 (D52.red s))

erase : (z : typ D55.Z) → Q (P z) ≡ 0ₖ 61
erase z = F.long {x = R z} (square55 z)

module Compare (z : typ D55.Z) (t : P z ≡ 0ₖ 58) where
  q = cong (Sq⁺ 58 2) t ∙ Sq⁺-zero 58 2
  module A = F.Compare {x = R z} (square55 z) q
  value : E 60
  value = Δ.δ 59 (erase z) (cong Q t ∙ zero)

  abstract
    base : value ≡ A.value
    base = cong (Δ.δ 59 (erase z)) (assoc _ _ _
      ∙ cong (_∙ D60.zero-at) (sym (cong-∙ D60.first (cong (Sq⁺ 58 2) t) (Sq⁺-zero 58 2))))

    reduced : (m : typ D59.Z) (a : R z ≡ D59.red m) →
      value ≡ Sq⁺ 59 1 (A.short a (D59.integral m))
    reduced m a = base ∙ A.integral m a

module From (s : typ D52.Z) where
  private module B = Compare (U s) (J₀ s) using (module A; base; value)
  Z : E 59
  Z = B.A.short (link s) (First.Pair.twice 56 (L s))

  abstract
    formula : B.value ≡ Sq⁺ 59 1 Z
    formula = B.base ∙ B.A.next (L s) (link s)
