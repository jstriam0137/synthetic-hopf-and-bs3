{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenDepth where

-- The rank in degree fourteen forces every d₀ observation to
-- survive projection to the sphere. The preceding Sq¹ step kills
-- the only possible competing observation at filtration three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import BinaryTowerLES using (V; module Op)
open import StableTower
open import AdamsAugmentation using (module TwoValues)
open import TowerImage using (Zero)
open import IndexTwoImage using (Wide; module Axis)
open import FiniteBinaryExtensions using (Two; Reduced; next; start; zero; last)
open import AdamsDoubleReadout using (module At)
import StableTimeline
import FourteenDoubles
open IsGroupHom

module Over (t : T₁₂) (odd : Op.Odd (V 58 (StableTimeline.Over.X₀ t))) where
  open StableTimeline.Over t using
    (X₀; X₁; X₂; X₃; X₄; X₅; X₆; X₇; u₇; module B₀; module B₁; module B₂; module B₃;
     module B₄; module B₅; module B₆; module C₀; module C₁; module D₆; module From)
  open FourteenDoubles.Over t using
    (a₄; hit₂; hit₄; step₂; step₄; step₅; invisible₃; module L₂; module L₃;
     module L₄; module L₅; module L₆)
  open From odd using (onto₂; onto₄)
  private module A = At 58 using (Hit)
  G = V 59 X₀
  f₁ = B₀.proj 59
  f₂ = compGroupHom (B₁.proj 59) f₁
  f₃ = compGroupHom (B₂.proj 59) f₂
  f₄ = compGroupHom (B₃.proj 59) f₃
  f₅ = compGroupHom (B₄.proj 59) f₄
  f₆ = compGroupHom (B₅.proj 59) f₅
  f₇ = compGroupHom (B₆.proj 59) f₆

  abstract
    sur : isSurjective f₂
    sur = compSurjective (B₁.proj 59) f₁ (C₁.all 59 tt) (C₀.all 59 tt)

    hit : A.Hit X₄ a₄
    hit = hit₄ onto₄

  module Rank (exponent : Two G) (rank : Wide G) where
    private
      module R = Axis (B₂.proj 59) f₂ L₂.r (L₂.kernel tt) L₂.dichotomy
      abstract
        base : Reduced G
        base = start exponent
        finite₁ : Reduced (V 59 X₁)
        finite₁ = next (B₀.proj 59) (B₀.kernel 59) base
        finite₂ : Reduced (V 59 X₂)
        finite₂ = next (B₁.proj 59) (B₁.kernel 59) finite₁
        finite₃ : Reduced (V 59 X₃)
        finite₃ = next (B₂.proj 59) (B₂.kernel 59) finite₂
        finite₄ : Reduced (V 59 X₄)
        finite₄ = next (B₃.proj 59) (B₃.kernel 59) finite₃
        finite₅ : Reduced (V 59 X₅)
        finite₅ = next (B₄.proj 59) (B₄.kernel 59) finite₄
        finite₆ : Reduced (V 59 X₆)
        finite₆ = next (B₅.proj 59) (B₅.kernel 59) finite₅
        finite₇ : Reduced (V 59 X₇)
        finite₇ = next (B₆.proj 59) (B₆.kernel 59) finite₆

    abstract
      vanishes : (x : π' 60 X₇) → x ≡ 1π' 60
      vanishes = zero finite₇ u₇

      two : Two (V 59 X₆)
      two = last (B₆.proj 59) (D₆.doubled 58) vanishes

    private
      abstract
        nonzero : ¬ Zero f₃
        nonzero = R.visible rank sur

        survives : ¬ Zero f₄
        survives z = T.rec Empty.isProp⊥ (λ { (v , live) →
          T.rec Empty.isProp⊥ (λ { (w , read , e) →
            nonzero (L₃.descend f₃ tt z ST.∣ w ∣₂
              (cong (fst f₂) e ∙ pres· (snd f₂) ST.∣ v ∣₂ ST.∣ v ∣₂ ∙ exponent (fst f₂ ST.∣ v ∣₂)) read) })
            (step₂ v live) }) (hit₂ onto₂)

        forces : (x : π' 60 X₄) → isInKer f₄ x → ¬ (¬ isInKer L₄.r x)
        forces = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → Empty.isProp⊥)) λ u h live →
          T.rec Empty.isProp⊥ (λ { (v , a , e) →
            T.rec Empty.isProp⊥ (λ { (w , b , d) →
              survives (L₄.descend f₄ tt
                (L₅.descend f₅ tt
                  (L₆.descend f₆ tt (λ x → cong (fst f₇) (vanishes x) ∙ pres1 (snd f₇))
                    ST.∣ w ∣₂ (cong (fst f₅) d ∙ pres· (snd f₅) ST.∣ v ∣₂ ST.∣ v ∣₂ ∙ exponent (fst f₅ ST.∣ v ∣₂)) b)
                  ST.∣ v ∣₂ (cong (fst f₄) e ∙ pres· (snd f₄) ST.∣ u ∣₂ ST.∣ u ∣₂ ∙ exponent (fst f₄ ST.∣ u ∣₂)) a)
                ST.∣ u ∣₂ h live) }) (step₅ v a) }) (step₄ u live)

    abstract
      invisible : (x : π' 60 X₄) → isInKer f₄ x → isInKer L₄.r x
      invisible x h = decide (TwoValues.cases 60 (fst L₄.r x))
        where
        decide : isInKer L₄.r x ⊎ (fst L₄.r x ≡ TwoValues.S.generator 60) → isInKer L₄.r x
        decide (inl a) = a
        decide (inr a) = Empty.rec (forces x h (λ e → TwoValues.S.nonzero 60 (sym a ∙ e)))

      reach : (x : π' 60 X₃) → isInKer (B₂.proj 59) x →
        isInIm (compGroupHom (B₄.proj 59) (B₃.proj 59)) x
      reach x h = T.rec T.squash₁ (λ { (v , e) →
        T.map (λ z → fst z , cong (fst (B₃.proj 59)) (snd z) ∙ e)
          (L₄.kernel tt v (invisible v (cong (fst f₂)
            (cong (fst (B₂.proj 59)) e ∙ h) ∙ pres1 (snd f₂)))) })
          (L₃.kernel tt x (invisible₃ x h))
