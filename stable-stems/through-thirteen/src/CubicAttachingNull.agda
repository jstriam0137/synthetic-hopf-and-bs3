{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicAttachingNull where

-- Resolve the ambiguity of each path by passing to a degree-four
-- precomposition. Both paths use the same factor. They can then be
-- pasted along the shuffle, and the factor is a unit on the α₁ axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.JamesBoundary using (third-attaching)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import ThirdCyclic using (H)
open import CubicCoefficient using (pair)
open import CubicMultiplier using (ψ; β; d; δ; n; recover; coefficient; swap)
open import CubicCompanions using (α; D)
open import CubicPaired using (Raw; selected)
import CubicPathChoice as Choice
import StemSeven.JamesReading as J
import PastedShuffle
import JamesTwelve
import SevenAlgebra
import BetaOne as B

private
  K = π'Gr 14 (S₊∙ 7)
  four : (x : fst K) → pos 4 ℤ[ K ]· x ≡ 1π' 15
  four x = multiply K x 2 2 ∙ cong (pos 2 ℤ[ K ]·_) (SevenAlgebra.source x)
    ∙ rUnitℤ· K (pos 2)

  module U = Choice.For {n = 9} J.stage JamesTwelve.four
  module V = Choice.For {n = 12} (S₊∙ 7) four
  t = third-attaching
  m = degree 10 80
  l = degree 13 80
  f = degree 13 n

  module P = PastedShuffle.For {C = S₊∙ 7} t α ψ m d l δ

  module At (r : Raw) where
    a = fst r
    b = fst (snd r)
    y = fst (snd (snd r))
    eq = snd (snd (snd r))

    abstract
      left : ∥ (a ∘∙ m) ∘∙ d ≡ (t ∘∙ ψ) ∘∙ d ∥₂
      left = U.choose (a ∘∙ m) (t ∘∙ ψ) (source-degree 10 80 a
        ∙ cong (pos 80 ℤ[ H ]·_) (fst eq) ∙ multiply H pair 8 10 ∙ sym coefficient)

      right : ∥ (b ∘∙ l) ∘∙ δ ≡ const∙ _ _ ∥₂
      right = ST.map (λ p → p ∙ ΣPathP (refl , sym (rUnit refl)))
        (V.choose (b ∘∙ l) (const∙ _ _) (source-degree 13 80 b ∙ snd (snd eq)))

    component : ∥ t ∘∙ β ≡ const∙ _ _ ∥₂
    component = ST.rec2 ST.squash₂ (λ p q → ST.map (P.paste a b y (fst (snd eq)) p q) swap) left right

abstract
  pointed : ∥ third-attaching ∘∙ B.α₁ 6 ≡ const∙ _ _ ∥₂
  pointed = PastedShuffle.recover t β f (B.α₁ 6)
    (ST.rec ST.squash₂ At.component selected) recover
