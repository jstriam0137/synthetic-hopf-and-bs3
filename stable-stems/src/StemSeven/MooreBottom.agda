{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreBottom where

-- The first pair of cells may be collapsed after multiplying by four.
-- This uses the exponents on the individual cells only.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import StemSeven.CircleExponents using (four; five)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.ProjectiveThree using (power-times)

module Pair (f : S₊ 3 → S₊ 3) where
  M = P.cofib f
  private
    collapse : M → S₊ 4
    collapse (P.inl tt) = north
    collapse (P.inr _) = south
    collapse (P.push x i) = merid x i

    module On (g : M → L) (p : (x : S₊ 3) → g (P.inr x) ≡ refl) where
      through : S₊ 4 → L
      through north = g (P.inl tt)
      through south = refl
      through (merid x i) = (cong g (P.push x) ∙ p (f x)) i
      triangle : (u : M) → g u ≡ through (collapse u)
      triangle (P.inl tt) = refl
      triangle (P.inr x) = p x
      triangle (P.push x i) j = compPath-filler (cong g (P.push x)) (p (f x)) j i

      twice : T.∥ ((u : M) → power 2 (g u) ≡ refl) ∥₁
      twice = T.map (λ h u → cong (power 2) (triangle u) ∙ h (collapse u))
        (Sphere.to-null 3 through 2 (five (Sphere.value 3 through)))

  abstract
    null : (g : M → L) → T.∥ ((u : M) → power 4 (g u) ≡ refl) ∥₁
    null g = T.rec T.squash₁ (λ p → T.map
      (λ h u → sym (power-times 2 2 (g u)) ∙ h u) (On.twice (power 2 ∘ g) p))
      (Sphere.to-null 2 (g ∘ P.inr) 2 (four (Sphere.value 2 (g ∘ P.inr))))

  private
    over : {X : Type₀} (a : M → X) (g : X → L)
      → ((u : M) → power 4 (g (a u)) ≡ refl) → P.cofib a → L
    over a g p (P.inl tt) = refl
    over a g p (P.inr x) = power 4 (g x)
    over a g p (P.push u i) = p u (~ i)

  abstract
    factor : {X : Type₀} (a : M → X) (g : X → L)
      → T.∥ Σ[ u ∈ (P.cofib a → L) ] ((x : X) → u (P.inr x) ≡ power 4 (g x)) ∥₁
    factor a g = T.map (λ p → over a g p , λ _ → refl) (null (g ∘ a))
