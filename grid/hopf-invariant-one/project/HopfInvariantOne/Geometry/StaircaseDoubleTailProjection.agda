{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseDoubleTailProjection where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Nat

module At (grid : Stair.Grid ℓ-zero) where
  private
    module S = Stair.Construction grid using (Stair; first; tail)
    module D = Down.Construction grid using (step; step-tail; step-first)
    open Stair.Grid grid renaming (vertical to v)
  module At (j : ℕ) where
    through : (s : ℕ) (u : ℕ) →
      D.step (suc (suc s)) u j ∘∙ (S.tail (suc (suc s)) u j ∘∙ (S.tail (suc s) (suc u) j ∘∙ S.first (suc s) (suc (suc u)) j))
      ≡ (S.tail (suc s) u j ∘∙ (S.tail s (suc u) j ∘∙ S.first s (suc (suc u)) j)) ∘∙ v (suc (suc u)) (s + j)
    through s u = sym (∘∙-assoc ds a₁ (b₁ ∘∙ c₁))
      ∙ cong (_∘∙ (b₁ ∘∙ c₁)) (D.step-tail (suc s) u j)
      ∙ ∘∙-assoc a₀ dm (b₁ ∘∙ c₁)
      ∙ cong (a₀ ∘∙_) (sym (∘∙-assoc dm b₁ c₁) ∙ cong (_∘∙ c₁) (D.step-tail s (suc u) j)
        ∙ ∘∙-assoc b₀ de c₁ ∙ cong (b₀ ∘∙_) (D.step-first s (suc (suc u)) j)
        ∙ sym (∘∙-assoc b₀ c₀ vert))
      ∙ sym (∘∙-assoc a₀ (b₀ ∘∙ c₀) vert)
      where
      ds = D.step (suc (suc s)) u j
      dm = D.step (suc s) (suc u) j
      de = D.step s (suc (suc u)) j
      a₁ = S.tail (suc (suc s)) u j
      a₀ = S.tail (suc s) u j
      b₁ = S.tail (suc s) (suc u) j
      b₀ = S.tail s (suc u) j
      c₁ = S.first (suc s) (suc (suc u)) j
      c₀ = S.first s (suc (suc u)) j
      vert = v (suc (suc u)) (s + j)
