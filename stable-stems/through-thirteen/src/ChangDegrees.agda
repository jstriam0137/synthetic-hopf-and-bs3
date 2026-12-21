{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangDegrees where

-- Normalize the filling of 4α by specifying its projection on the
-- highest cell. The prescribed path is obtained by pulling the null
-- of 2η back along a double, thus removing its ambiguity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.ClassicalLow using (first)
open import UnstableClient using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree; ordinary-degree-class)
open import LowProducts using (η)
open import MooreEtaCell using (Y)
open import ChangLetters using (module Four; α)
open import ChangSource using (P₁; square; Rep)
open import ChangMatrix using (first-column)
import ChangPaths
import ChangTop
import CubicNullComponents

d = degree 15 2
δ = suspFun∙ (fst (degree 14 2))
D = d ∘∙ δ
U = degree 16 2

private
  S = S₊∙ 16
  W = S₊∙ 15
  X = S₊∙ 14
  Q = π'Gr 16 W

  abstract
    erased : (v : S₊∙ 17 →∙ W) → ∣ v ∘∙ suspFun∙ (fst δ) ∣₂ ≡ 1π' 17
    erased v = cong (fst (π'∘∙Hom 16 v))
      (cong (ST.map (λ f → suspFun∙ (fst f))) (ordinary-degree-class 14 2))
      ∙ ordinary-source-degree 15 2 v ∙ Chart.period 1 Q (second-stem 11) ∣ v ∣₂

    pulled : ∥ (η 12 ∘∙ d) ∘∙ δ ≡ const∙ _ _ ∥₂
    pulled = CubicNullComponents.On.At.choose {D = W} δ erased (η 12 ∘∙ d)
      (source-degree 15 2 (η 12) ∙ Chart.period 1 (π'Gr 15 W) (first 12) ∣ η 12 ∣₂)

    projected : ∥ square ∘∙ D ≡ const∙ _ _ ∥₂
    projected = ST.map (λ p → ∘∙-assoc (η 11) (η 12) D
      ∙ cong (η 11 ∘∙_) (sym (∘∙-assoc (η 12) d δ) ∙ p)
      ∙ snd (post∘∙ S (η 11))) pulled

  module ViaTop = ChangPaths.Reflect {n = 15} P₁ ChangTop.injective
    (λ x → T.∣ ChangTop.section x , ChangTop.projects x ∣₁)

module At (w : Rep) where
  a = fst w
  private
    abstract
      zero : ∣ a ∘∙ D ∣₂ ≡ 1π' 16
      zero = cong ∣_∣₂ (sym (∘∙-assoc a d δ)) ∙ ordinary-source-degree 14 2 (a ∘∙ d)
        ∙ cong (pos 2 ℤ[ Four.A ]·_) (source-degree 15 2 a
          ∙ cong (pos 2 ℤ[ Four.A ]·_) (fst (snd w)))
        ∙ sym (multiply Four.A α 2 2) ∙ first-column

      top : ∥ P₁ ∘∙ (a ∘∙ D) ≡ const∙ _ _ ∥₂
      top = ST.map (λ p → sym (∘∙-assoc P₁ a D) ∙ cong (_∘∙ D) (snd (snd w)) ∙ p) projected

  left : ∥ a ∘∙ D ≡ const∙ _ _ ∥₂
  left = ViaTop.choose (a ∘∙ D) zero top
