{-# OPTIONS --safe --cubical --guardedness #-}
module PointedSectionClass where

-- An extra degree of connectivity turns mere existence by dimension
-- into a canonical component.  Allow an additional choice of pointing
-- (or any connected family) over the section.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; inhabited)

module At {A : Type₀} {d : ℕ} (dim : Dimension ℓ-zero d A)
  (P : A → Type₀) (c : (x : A) → isConnected (2 + d) (P x))
  (B : ((x : A) → P x) → Type₀) (b : (s : (x : A) → P x) → isConnected 2 (B s)) where

  Choice = Σ[ s ∈ ((x : A) → P x) ] B s

  private
    exists : T.∥ Choice ∥₁
    exists = T.rec T.squash₁ (λ s → T.map (s ,_) (inhabited (isConnectedSubtr 1 1 (b s))))
      (dim P (λ x → isConnectedSubtr (1 + d) 1 (c x)))

    same : (u v : Choice) → S.∣ u ∣₂ ≡ S.∣ v ∣₂
    same (s , a) (t , e) = T.rec (S.squash₂ _ _) path
      (dim (λ x → s x ≡ t x) (λ x → isConnectedPath (1 + d) (c x) (s x) (t x)))
      where
      path : ((x : A) → s x ≡ t x) → S.∣ s , a ∣₂ ≡ S.∣ t , e ∣₂
      path p = T.rec (S.squash₂ _ _) (λ q i → S.∣ funExt p i , q i ∣₂)
        (inhabited (isConnectedPathP 1 {A = λ i → B (funExt p i)} (b t) a e))

  abstract
    chosen : S.∥ Choice ∥₂
    chosen = T.rec→Set S.squash₂ S.∣_∣₂ same exists
