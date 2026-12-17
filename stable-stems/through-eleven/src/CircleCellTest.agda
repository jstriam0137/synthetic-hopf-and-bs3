{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleCellTest where

-- The degrees 3, 5 and 7 control the obstruction calculation.
-- The extension is required only up to the thirteen-skeleton.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.MiddleDegree as Middle
import StemSeven.JamesNine as Nine
open import StemSeven.TorsionTransfer using (inverse)
open import SevenIncidence using (Long)
open import CellObstruction

module On (c : Long) where
  open Long c using (e; a₁₁; a₁₂; a₁₃)
  open Enhanced e
  X₅ = P.cofib a₄
  X₈ = P.cofib a₇
  X₁₀ = P.cofib a₉
  X₁₂ = P.cofib a₁₁
  X₁₃ = P.cofib a₁₂
  include : X₅ → X₁₃
  include x = P.inr (P.inr (P.inr (P.inr (P.inr (P.inr (P.inr (P.inr x)))))))

  module With (B : Pointed₀)
      (p₄ : Period 3 4 (Ω B)) (p₅ : Period 1 5 (Ω B)) (p₆ : Period 1 6 (Ω B))
      (q₈ : Period 9 8 B) (p₈ : Period 9 8 (Ω B))
      (p₉ : Period 1 9 (Ω B)) (p₁₀ : Period 1 10 (Ω B)) (q₁₂ : Period 9 12 B) where
    private
      L = typ (Ω B)
      module D = Middle.On t r₆ e₆ r₈ e₈

      abstract
        start : (v : S₊∙ 5 →∙ Ω B) → Extend a₅ (fst v ∘ collapse)
        start v = T.rec T.squash₁ (λ { (p , d) →
          attach a₅ (fst v ∘ collapse) (Incidence.kill 4 (D.u , p) 3 d v (p₄ _)) }) D.degree₃

        middle : (h : X₈ → L) → T.∥ Σ[ k ∈ (X₁₀ → L) ] ((x : X₈) → k (P.inr (P.inr x)) ≡ h x) ∥₁
        middle h = T.rec T.squash₁ (λ { (p , d) →
          Pair.both {B} 7 a₈ a₉ p 5 9 d (inverse 9 5 2 1 refl) q₈ p₈ h }) (Nine.Final.degree-five t)

        finish : (h : X₁₂ → L) → Extend a₁₂ h
        finish h = T.rec T.squash₁ (λ { (p , d) →
          Pair.first {B} 11 a₁₂ a₁₃ p 7 9 d (inverse 9 7 4 3 refl) q₁₂ h }) (Long.pointed c)

    abstract
      extend : (v : S₊∙ 5 →∙ Ω B) →
        T.∥ Σ[ k ∈ (X₁₃ → L) ] ((x : X₅) → k (include x) ≡ fst v (collapse x)) ∥₁
      extend v =
        T.rec T.squash₁ (λ { (h₆ , s₆) →
        T.rec T.squash₁ (λ { (h₇ , s₇) →
        T.rec T.squash₁ (λ { (h₈ , s₈) →
        T.rec T.squash₁ (λ { (h₁₀ , s₁₀) →
        T.rec T.squash₁ (λ { (h₁₁ , s₁₁) →
        T.rec T.squash₁ (λ { (h₁₂ , s₁₂) →
        T.map (λ { (h , s) → h , λ x →
          s _ ∙ s₁₂ _ ∙ s₁₁ _ ∙ s₁₀ _ ∙ s₈ _ ∙ s₇ _ ∙ s₆ x })
          (finish h₁₂) })
          (attach a₁₁ h₁₁ (trivial 10 p₁₀ (h₁₁ ∘ a₁₁))) })
          (attach a₁₀ h₁₀ (trivial 9 p₉ (h₁₀ ∘ a₁₀))) })
          (middle h₈) })
          (attach a₇ h₇ (trivial 6 p₆ (h₇ ∘ a₇))) })
          (attach a₆ h₆ (trivial 5 p₅ (h₆ ∘ a₆))) })
          (start v)
