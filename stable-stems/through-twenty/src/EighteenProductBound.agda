{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenProductBound where

-- Every class in the eleventh stem lifts to filtration five.
-- Precomposition by any element of the seventh stem therefore
-- lands in filtration six, where only one binary factor is left.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import BinaryTowerLES using (V; module Op)
open import TowerEstimate using (Separated)
open import TowerImage using (Zero; module Through)
open import StableProfiles
open import StableTower
import StableTimeline
import StableDivision
import TowerPrecomposition
import ObservationExact
import DyadicPowers
open IsGroupHom

S = S₊∙ 46
X = V 63 S
twice = DyadicPowers.At.mul (Group→AbGroup X (π'-comm 62 {A = S})) 1

module In {G : Group₀} (f : GroupHom X G) (sep : Separated f) where
  d = compGroupHom twice f
  private
    module Over (t : T₁₂) where
      open StableTimeline.Over t
      module D₁₀ = ObservationExact.At P10 35 X₁₀ o₁₀ using (doubled)
      p₁ = B₀.proj 63
      p₂ = compGroupHom (B₁.proj 63) p₁
      p₃ = compGroupHom (B₂.proj 63) p₂
      p₄ = compGroupHom (B₃.proj 63) p₃
      p₅ = compGroupHom (B₄.proj 63) p₄
      p₆ = compGroupHom (B₅.proj 63) p₅
      p₇ = compGroupHom (B₆.proj 63) p₆
      p₈ = compGroupHom (B₇.proj 63) p₇
      p₉ = compGroupHom (B₈.proj 63) p₈
      down = compGroupHom (B₉.proj 63) p₉

      abstract
        last : Zero (compGroupHom down d)
        last x = T.rec (Op.is-set G _ _) (λ { (v , e) →
          cong (fst f) (sym (pres· (snd down) x x) ∙ cong (fst down) (sym e)) ∙
          sep (compGroupHom (B₁₀.proj 63) down) halves v }) (D₁₀.doubled 62 x)
          where
          halves : Op.Halves (V 63 X₁₁)
          halves = B₁₁.div 63 (C₁₁.absent 63 tt) (StableDivision.positive t 17 (2 , refl))

        late : Zero (compGroupHom p₆ d)
        late = Through.descend (B₆.proj 63) (compGroupHom p₆ d) (C₆.all 63 tt)
          (Through.descend (B₇.proj 63) (compGroupHom p₇ d) (C₇.all 63 tt)
            (Through.descend (B₈.proj 63) (compGroupHom p₈ d) (C₈.all 63 tt)
              (Through.descend (B₉.proj 63) (compGroupHom p₉ d) (C₉.all 63 tt) last)))

      module By (g : S₊∙ 64 →∙ S₊∙ 57) where
        module P = TowerPrecomposition.At 56 63 g using (module Layer; Kills)
        abstract
          products : P.Kills {S} d
          products = P.Layer.previous P0 45 X₀ o₀ d (C₀.all 56 tt)
            (P.Layer.previous P1 44 X₁ o₁ (compGroupHom p₁ d) (C₁.all 56 tt)
              (P.Layer.previous P2 43 X₂ o₂ (compGroupHom p₂ d) (C₂.all 56 tt)
                (P.Layer.previous P3 42 X₃ o₃ (compGroupHom p₃ d) (C₃.all 56 tt)
                  (P.Layer.previous P4 41 X₄ o₄ (compGroupHom p₄ d) (C₄.all 56 tt)
                    (P.Layer.last P5 40 X₅ o₅ (compGroupHom p₅ d) (<→≢ (6 , refl)) late)))))

  module Tail (t : T₁₂) = Over t using (p₁; p₂; p₃; p₄; p₅; p₆; late)

  abstract
    products : (g : S₊∙ 64 →∙ S₊∙ 57) (x : π' 57 S) →
      isInKer d (TowerPrecomposition.At.pre 56 63 g {S} x)
    products g x = T.rec (Op.is-set G _ _) (λ t → Over.By.products t g x) exists₁₂
