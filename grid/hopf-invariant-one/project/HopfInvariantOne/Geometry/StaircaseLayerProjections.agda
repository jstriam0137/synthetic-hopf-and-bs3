{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseLayerProjections where

-- The actual projections of the finite vertical staircase layer.  The
-- recursion is proved for full pointed maps, then evaluated on the entire
-- ambient pushout, including its overlap. No detection into a wedge.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Sum using (_⊎_)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircaseLayers as Layers
import HopfInvariantOne.Geometry.StaircaseLocalLayer as Local
import HopfInvariantOne.Geometry.WedgeProjectionNaturality as W
import HopfInvariantOne.Geometry.WedgeEquivalence as We
import HopfInvariantOne.Geometry.PointedCofiberPushoutProjections as P

Slot : ℕ → Type₀
Slot zero = Unit
Slot (suc n) = Unit ⊎ Slot n

module Construction {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  module L = Layers.Construction grid
  module V = L.V
  module S = V.S

  selected : (n i j : ℕ) → Slot n → Pointed ℓ
  selected zero i j _ = V.Cell i j
  selected (suc n) i j (Sum.inl _) = V.Cell i (suc (n + j))
  selected (suc n) i j (Sum.inr k) = selected n (suc i) j k

  project : (n i j : ℕ) (k : Slot n) → L.WedgeLayers n i j →∙ selected n i j k
  project zero i j _ = idfun∙ (V.Cell i j)
  project (suc n) i j (Sum.inl _) = W.left _ _
  project (suc n) i j (Sum.inr k) = project n (suc i) j k ∘∙ W.right _ _

  layer-projection : (n i j : ℕ) (k : Slot n)
    → cofib∙ (V.step n i j .fst) →∙ selected n i j k
  layer-projection n i j k = project n i j k ∘∙ ≃∙map (L.equivalence n i j)

  module Next (n i j : ℕ) where
    module Q = P.Construction (h i (suc (suc (n + j))))
      (h i (suc (n + j))) (S.first n (suc i) j ∘∙ v (suc i) (n + j))
      (v (suc i) (suc (n + j))) (v i (suc (n + j)))
      (V.step n (suc i) j) (S.first (suc n) (suc i) j)
      (sym (square i (suc (n + j)))) (V.step-first n (suc i) j)

    H = V.Cell i (suc (n + j))
    E = L.equivalence n (suc i) j
    Vmap = ≃∙map (V.successor-layer n i j)
    Wmap = ≃∙map (We.right H E)

    private
      to-left : W.left H _ ∘∙ Vmap ≡ Q.left-projection
      to-left = ΣPathP (refl , sym (rUnit _))
      to-right : W.right H _ ∘∙ Vmap ≡ Q.right-projection
      to-right = ΣPathP (refl , sym (rUnit _))

      wedge-left : W.left H _ ∘∙ Wmap ≡ W.left H _
      wedge-left = W.General.left-square (idEquiv∙ H) E ∙ ∘∙-idʳ (W.left H _)

      wedge-right : W.right H _ ∘∙ Wmap ≡ ≃∙map E ∘∙ W.right H _
      wedge-right = W.General.right-square (idEquiv∙ H) E

    first-projection : layer-projection (suc n) i j (Sum.inl tt) ≡ Q.left-projection
    first-projection = sym (∘∙-assoc (W.left H _) Wmap Vmap)
      ∙ cong (_∘∙ Vmap) wedge-left ∙ to-left

    tail-projection : (k : Slot n) → layer-projection (suc n) i j (Sum.inr k)
      ≡ layer-projection n (suc i) j k ∘∙ Q.right-projection
    tail-projection k = ∘∙-assoc t (W.right H _) (Wmap ∘∙ Vmap)
      ∙ cong (t ∘∙_) (sym (∘∙-assoc (W.right H _) Wmap Vmap))
      ∙ cong (λ u → t ∘∙ (u ∘∙ Vmap)) wedge-right
      ∙ cong (t ∘∙_) (∘∙-assoc (≃∙map E) (W.right H _) Vmap)
      ∙ cong (λ u → t ∘∙ (≃∙map E ∘∙ u)) to-right
      ∙ sym (∘∙-assoc t (≃∙map E) Q.right-projection)
      where t = project n (suc i) j k

    first-ambient : (z : typ (S.Stair (suc n) i j))
      → layer-projection (suc n) i j (Sum.inl tt) .fst (inr z) ≡ Q.left-ambient z
    first-ambient z = cong (λ u → u .fst (inr z)) first-projection ∙ Q.left-normal-form z

    tail-ambient : (k : Slot n) (z : typ (S.Stair (suc n) i j))
      → layer-projection (suc n) i j (Sum.inr k) .fst (inr z)
        ≡ layer-projection n (suc i) j k .fst (Q.right-ambient z)
    tail-ambient k z = cong (λ u → u .fst (inr z)) (tail-projection k)
      ∙ cong (layer-projection n (suc i) j k .fst) (Q.right-normal-form z)

  terminal-ambient : (i j : ℕ) (x : typ (D i j))
    → layer-projection 0 i j tt .fst (inr x) ≡ inr (inr x)
  terminal-ambient i j x = Local.Construction.T.comparison-ambient grid i j x
