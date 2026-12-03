{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseAllOverlapPaths where

-- All internal overlaps of a finite vertical staircase, and the action
-- of its actual layer projection on those paths (including both endpoints).
-- The top overlap either uses the left cofiber cone or the right cofiber
-- cone followed by the specified factorization homotopy. Deeper overlaps
-- are constant for a head projection, recursive for a tail projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum.Base using (_⊎_) renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Layers

Segment : ∀ {ℓ} → Type ℓ → Type ℓ
Segment X = Σ[ x ∈ X ] Σ[ y ∈ X ] (x ≡ y)
seg : ∀ {ℓ} {X : Type ℓ} {x y : X} → x ≡ y → Segment X
seg {x = x} {y} p = x , y , p
mapSeg : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} → (X → Y) → Segment X → Segment Y
mapSeg f (x , y , p) = f x , f y , cong f p
mapPath : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} {f g : X → Y}
  → ((x : X) → f x ≡ g x) → (p : Segment X) → mapSeg f p ≡ mapSeg g p
mapPath e p i = mapSeg (λ x → e x i) p

Edges : ℕ → Type₀
Edges zero = ⊥
Edges (suc n) = Unit ⊎ Edges n

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  module P = Layers.Construction grid
  module S = P.S
  module V = P.V
  open Layers using (Slot)
  Overlap : (n i j : ℕ) → Edges n → Pointed ℓ
  Overlap (suc n) i j (left _) = D (suc i) (suc (n + j))
  Overlap (suc n) i j (right e) = Overlap n (suc i) j e

  edge : (n i j : ℕ) (e : Edges n) → typ (Overlap n i j e) → Segment (typ (S.Stair n i j))
  edge (suc n) i j (left tt) x = seg (push x)
  edge (suc n) i j (right e) x = mapSeg inr (edge n (suc i) j e x)

  normalized : (n i j : ℕ) (k : Slot n) (e : Edges n) (x : typ (Overlap n i j e))
    → Segment (typ (P.selected n i j k))
  normalized (suc n) i j (left tt) (left tt) x = seg (sym (push (inr x)))
  normalized (suc n) i j (left tt) (right e) x = seg (refl {x = inl tt})
  normalized (suc n) i j (right k) (left tt) x = mapSeg (P.layer-projection n (suc i) j k .fst)
    (seg (push (S.first (suc n) (suc i) j .fst x) ∙ cong inr (λ a → V.step-first n (suc i) j a .fst x)))
  normalized (suc n) i j (right k) (right e) x = normalized n (suc i) j k e x

  computes : (n i j : ℕ) (k : Slot n) (e : Edges n) (x : typ (Overlap n i j e))
    → mapSeg (λ z → P.layer-projection n i j k .fst (inr z)) (edge n i j e x) ≡ normalized n i j k e x
  computes (suc n) i j (left tt) (left tt) x = mapPath (P.Next.first-ambient n i j) (seg (push x))
  computes (suc n) i j (left tt) (right e) x = mapPath (P.Next.first-ambient n i j)
    (mapSeg inr (edge n (suc i) j e x))
  computes (suc n) i j (right k) (left tt) x = mapPath (P.Next.tail-ambient n i j k) (seg (push x))
  computes (suc n) i j (right k) (right e) x = mapPath (P.Next.tail-ambient n i j k)
    (mapSeg inr (edge n (suc i) j e x)) ∙ computes n (suc i) j k e x
