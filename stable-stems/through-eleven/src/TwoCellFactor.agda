{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwoCellFactor where

-- A factorization through a map on the lower skeleton propagates
-- through every further cell, by pushing the attaching map forward.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.ProjectiveExtension using (L)
open import CellPowers using (Vanishes; module Cell)

module Along {A X Y : Type₀} (a : A → X) (m : X → Y) where
  map : P.cofib a → P.cofib (m ∘ a)
  map (P.inl _) = P.inl tt
  map (P.inr x) = P.inr (m x)
  map (P.push u i) = P.push u i

  private
    module Given {Z : Type₀} (f : P.cofib a → Z) (h : Y → Z)
      (e : (f ∘ P.inr) ≡ h ∘ m) where
      out : P.cofib (m ∘ a) → Z
      out (P.inl _) = f (P.inl tt)
      out (P.inr y) = h y
      out (P.push u i) = (cong f (P.push u) ∙ funExt⁻ e (a u)) i

      edge : (x : P.cofib a) → f x ≡ out (map x)
      edge (P.inl _) = refl
      edge (P.inr x) = funExt⁻ e x
      edge (P.push u i) j = compPath-filler (cong f (P.push u)) (funExt⁻ e (a u)) j i

  abstract
    factor : {Z : Type₀} (f : P.cofib a → Z) →
      T.∥ Σ[ h ∈ (Y → Z) ] (f ∘ P.inr) ≡ h ∘ m ∥₁ →
      T.∥ Σ[ h ∈ (P.cofib (m ∘ a) → Z) ] f ≡ h ∘ map ∥₁
    factor f = T.map λ { (h , e) → Given.out f h e , funExt (Given.edge f h e) }

module On {X : Type₀} (a₈ : S₊ 8 → X) (a₉ : S₊ 9 → P.cofib a₈) where
  g : S₊ 9 → S₊ 9
  g = collapse ∘ a₉
  U₁₀ = P.cofib g
  m₁₀ : P.cofib a₉ → U₁₀
  m₁₀ = Along.map a₉ collapse

  abstract
    factor : (f : P.cofib a₉ → L) → Vanishes {X = X} (λ x → f (P.inr (P.inr x))) →
      T.∥ Σ[ h ∈ (U₁₀ → L) ] f ≡ h ∘ m₁₀ ∥₁
    factor f low = Along.factor a₉ collapse f
      (T.map (λ { (h , p) → h , funExt p }) (Cell.factor a₈ (f ∘ P.inr) low))
