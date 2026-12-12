{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TwoCells where

-- Two consecutive cells. The first collapse survives the second attachment.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Pushout using (cofib; inr)
open import Cubical.HITs.Sn using (S₊)
open import StemSeven.CellCollapse using (collapse)

Two : ℕ → Type₀ → Type₀ → Type₀
Two k X Y =
  Σ[ u ∈ (S₊ (suc k) → X) ] Σ[ v ∈ (S₊ (suc (suc k)) → cofib u) ]
    (cofib v ≃ Y) ×
    (Σ[ r ∈ (cofib v → S₊ (suc (suc k))) ] ((x : cofib u) → r (inr x) ≡ collapse x))
