{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.Staircase where

-- Finite diagonal staircases built from the actual pointed pushout.
-- A grid includes specified commuting squares. The downward map and
-- its two full pointed computation laws use those supplied squares.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNaturality as PN
import HopfInvariantOne.Geometry.PointedPushoutMap as PM

record Grid (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    D : ℕ → ℕ → Pointed ℓ
    horizontal : (i j : ℕ) → D (suc i) j →∙ D i j
    vertical : (i j : ℕ) → D i (suc j) →∙ D i j
    square : (i j : ℕ)
      → horizontal i j ∘∙ vertical (suc i) j
        ≡ vertical i j ∘∙ horizontal i (suc j)

module Construction {ℓ : Level} (grid : Grid ℓ) where
  open Grid grid renaming (horizontal to h; vertical to v)

  -- The n+1 vertices run from D(i,n+j) to D(i+n,j).
  -- Using n+j makes the endpoint degree compute in the recursion.
  mutual
    Stair : ℕ → ℕ → ℕ → Pointed ℓ
    Stair zero i j = D i j
    Stair (suc n) i j = P.PointedPushout
      (h i (suc (n + j))) (first n (suc i) j ∘∙ v (suc i) (n + j))

    first : (n i j : ℕ) → D i (n + j) →∙ Stair n i j
    first zero i j = idfun∙ (D i j)
    first (suc n) i j = P.Universal.left
      (h i (suc (n + j))) (first n (suc i) j ∘∙ v (suc i) (n + j))

  module Join (n i j : ℕ) = P.Universal
    (h i (suc (n + j))) (first n (suc i) j ∘∙ v (suc i) (n + j))
  module JoinNatural (n i j : ℕ) = PN.Construction
    (h i (suc (n + j))) (first n (suc i) j ∘∙ v (suc i) (n + j))

  tail : (n i j : ℕ) → Stair n (suc i) j →∙ Stair (suc n) i j
  tail = Join.right

  glue : (n i j : ℕ)
    → first (suc n) i j ∘∙ h i (suc (n + j))
      ≡ tail n i j ∘∙ (first n (suc i) j ∘∙ v (suc i) (n + j))
  glue = Join.glue

  mutual
    horizontal : (n i j : ℕ) → Stair n (suc i) j →∙ Stair n i j
    horizontal zero i j = h i j
    horizontal (suc n) i j = PM.Construction.map
      (h (suc i) (suc (n + j))) (first n (suc (suc i)) j ∘∙ v (suc (suc i)) (n + j))
      (h i (suc (n + j))) (first n (suc i) j ∘∙ v (suc i) (n + j))
      (h (suc i) (suc (n + j))) (h i (suc (n + j))) (horizontal n (suc i) j)
      refl (horizontal-square n i j)

    horizontal-first : (n i j : ℕ)
      → horizontal n i j ∘∙ first n (suc i) j ≡ first n i j ∘∙ h i (n + j)
    horizontal-first zero i j = ∘∙-idˡ (h i j) ∙ sym (∘∙-idʳ (h i j))
    horizontal-first (suc n) i j = PM.Construction.map-left
      (h (suc i) (suc (n + j))) (first n (suc (suc i)) j ∘∙ v (suc (suc i)) (n + j))
      (h i (suc (n + j))) (first n (suc i) j ∘∙ v (suc i) (n + j))
      (h (suc i) (suc (n + j))) (h i (suc (n + j))) (horizontal n (suc i) j)
      refl (horizontal-square n i j)

    horizontal-square : (n i j : ℕ)
      → horizontal n (suc i) j ∘∙ (first n (suc (suc i)) j ∘∙ v (suc (suc i)) (n + j))
        ≡ (first n (suc i) j ∘∙ v (suc i) (n + j)) ∘∙ h (suc i) (suc (n + j))
    horizontal-square n i j =
      sym (∘∙-assoc (horizontal n (suc i) j) (first n (suc (suc i)) j) (v (suc (suc i)) (n + j)))
      ∙ cong (_∘∙ v (suc (suc i)) (n + j)) (horizontal-first n (suc i) j)
      ∙ ∘∙-assoc (first n (suc i) j) (h (suc i) (n + j)) (v (suc (suc i)) (n + j))
      ∙ cong (first n (suc i) j ∘∙_) (square (suc i) (n + j))
      ∙ sym (∘∙-assoc (first n (suc i) j) (v (suc i) (n + j)) (h (suc i) (suc (n + j))))

  horizontal-tail : (n i j : ℕ)
    → horizontal (suc n) i j ∘∙ tail n (suc i) j ≡ tail n i j ∘∙ horizontal n (suc i) j
  horizontal-tail n i j = PM.Construction.map-right
    (h (suc i) (suc (n + j))) (first n (suc (suc i)) j ∘∙ v (suc (suc i)) (n + j))
    (h i (suc (n + j))) (first n (suc i) j ∘∙ v (suc i) (n + j))
    (h (suc i) (suc (n + j))) (h i (suc (n + j))) (horizontal n (suc i) j)
    refl (horizontal-square n i j)

  step-cocone : (n i j : ℕ)
    → P.Cocone (h i (suc (n + j))) (first n (suc i) j ∘∙ v (suc i) (n + j)) (Stair n i j)
  step-cocone n i j = (first n i j ∘∙ v i (n + j)) , horizontal n i j ,
    (∘∙-assoc (first n i j) (v i (n + j)) (h i (suc (n + j)))
     ∙ cong (first n i j ∘∙_) (sym (square i (n + j)))
     ∙ sym (∘∙-assoc (first n i j) (h i (n + j)) (v (suc i) (n + j)))
     ∙ cong (_∘∙ v (suc i) (n + j)) (sym (horizontal-first n i j))
     ∙ ∘∙-assoc (horizontal n i j) (first n (suc i) j) (v (suc i) (n + j)))

  step : (n i j : ℕ) → Stair (suc n) i j →∙ Stair n i j
  step n i j = Join.rec n i j (Stair n i j) (step-cocone n i j)

  step-first : (n i j : ℕ)
    → step n i j ∘∙ first (suc n) i j ≡ first n i j ∘∙ v i (n + j)
  step-first n i j = JoinNatural.rec-left n i j (Stair n i j) (step-cocone n i j)

  step-tail : (n i j : ℕ) → step n i j ∘∙ tail n i j ≡ horizontal n i j
  step-tail n i j = JoinNatural.rec-right n i j (Stair n i j) (step-cocone n i j)

  -- The complete recursor compatibility supplies the two squares and
  -- the path between their glue fields together; it includes the cube.
  step-glue : (n i j : ℕ)
    → JoinNatural.restrict n i j (Stair n i j) (step n i j) ≡ step-cocone n i j
  step-glue n i j = JoinNatural.restrict-rec n i j (Stair n i j) (step-cocone n i j)

  diagonal : ℕ → Pointed ℓ
  diagonal s = Stair s 0 0

  layerMap : (s : ℕ) → diagonal (suc s) →∙ diagonal s
  layerMap s = step s 0 0
