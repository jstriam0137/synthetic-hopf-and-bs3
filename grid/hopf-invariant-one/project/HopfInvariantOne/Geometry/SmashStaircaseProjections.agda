{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashStaircaseProjections where

-- The projections of the finite wedge of actual smash layers compute
-- on all diagonal vertices. Computation is through the constructed
-- wedge equivalence and its full pointed projection naturality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum as Sum
open import Cubical.HITs.Pushout.Base using (inr; cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.SmashStaircaseLayers as Layers
import HopfInvariantOne.Geometry.StaircaseProjectionVertices as Vertices
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Proj
import HopfInvariantOne.Geometry.WedgeProjectionNaturality as W
import HopfInvariantOne.Geometry.SmashPushoutProduct as Prod
import HopfInvariantOne.Geometry.CofiberCounit as Cof
open Proj using (Slot)

module Construction {ℓ : Level} (F G : ℕ → Pointed ℓ)
  (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where

  module S = Layers.Construction F G f g
  module V = Vertices.Construction S.grid
  module P = V.P

  selected : (n i j : ℕ) → Slot n → Pointed ℓ
  selected zero i j _ = S.Cell i j
  selected (suc n) i j (Sum.inl _) = S.Cell i (suc (n + j))
  selected (suc n) i j (Sum.inr k) = selected n (suc i) j k

  selected-equivalence : (n i j : ℕ) (k : Slot n) → P.selected n i j k ≃∙ selected n i j k
  selected-equivalence zero i j _ = S.cell-equivalence i j
  selected-equivalence (suc n) i j (Sum.inl _) = S.cell-equivalence i (suc (n + j))
  selected-equivalence (suc n) i j (Sum.inr k) = selected-equivalence n (suc i) j k

  project : (n i j : ℕ) (k : Slot n) → S.SmashLayers n i j →∙ selected n i j k
  project zero i j _ = idfun∙ _
  project (suc n) i j (Sum.inl _) = W.left _ _
  project (suc n) i j (Sum.inr k) = project n (suc i) j k ∘∙ W.right _ _

  project-square : (n i j : ℕ) (k : Slot n)
    → project n i j k ∘∙ ≃∙map (S.cellwise-equivalence n i j)
      ≡ ≃∙map (selected-equivalence n i j k) ∘∙ P.project n i j k
  project-square zero i j k = ∘∙-idʳ _ ∙ sym (∘∙-idˡ _)
  project-square (suc n) i j (Sum.inl _) =
    W.General.left-square (S.cell-equivalence i (suc (n + j))) (S.cellwise-equivalence n (suc i) j)
  project-square (suc n) i j (Sum.inr k) =
    ∘∙-assoc t target-right (≃∙map (S.cellwise-equivalence (suc n) i j))
    ∙ cong (t ∘∙_) (W.General.right-square (S.cell-equivalence i (suc (n + j))) E)
    ∙ sym (∘∙-assoc t (≃∙map E) source-right)
    ∙ cong (λ (u : P.L.WedgeLayers n (suc i) j →∙ selected n (suc i) j k) → u ∘∙ source-right)
        (project-square n (suc i) j k)
    ∙ ∘∙-assoc (≃∙map (selected-equivalence n (suc i) j k)) (P.project n (suc i) j k) source-right
    where
    E = S.cellwise-equivalence n (suc i) j
    t = project n (suc i) j k
    source-right = W.right (P.V.Cell i (suc (n + j))) (P.L.WedgeLayers n (suc i) j)
    target-right = W.right (S.Cell i (suc (n + j))) (S.SmashLayers n (suc i) j)

  layer-projection : (n i j : ℕ) (k : Slot n)
    → cofib∙ (S.V.step n i j .fst) →∙ selected n i j k
  layer-projection n i j k = project n i j k ∘∙ ≃∙map (S.equivalence n i j)

  layer-square : (n i j : ℕ) (k : Slot n) → layer-projection n i j k
    ≡ ≃∙map (selected-equivalence n i j k) ∘∙ P.layer-projection n i j k
  layer-square n i j k = sym (∘∙-assoc (project n i j k) (≃∙map (S.cellwise-equivalence n i j))
      (≃∙map (P.L.equivalence n i j)))
    ∙ cong (_∘∙ ≃∙map (P.L.equivalence n i j)) (project-square n i j k)
    ∙ ∘∙-assoc _ (P.project n i j k) (≃∙map (P.L.equivalence n i j))

  quotients : (i j : ℕ) → F i ⋀∙ G j →∙ S.Cell i j
  quotients i j = Cof.PointedArrow.quotient (f i) ⋀→∙ Cof.PointedArrow.quotient (g j)

  selected-cell-computation : (i j : ℕ) (x : typ (F i ⋀∙ G j))
    → ≃∙map (S.cell-equivalence i j) .fst (inr (inr x)) ≡ quotients i j .fst x
  selected-cell-computation i j x =
    cong (≃∙map M.vertical-first .fst) (sym (M.Orders.second-ambient x))
    ∙ cong (λ u → u .fst (inr x)) M.total-order-agreement
    ∙ cong (M.horizontal-forward .fst) (M.Orders.first-ambient x)
    ∙ cong (λ u → u .fst x) M.ambient-quotient-square
    where module M = Prod.Construction (f i) (g j)

  expected : (n i j : ℕ) (k r : Slot n) → typ (V.Vertex n i j r) → typ (selected n i j k)
  expected zero i j k r x = quotients i j .fst x
  expected (suc n) i j (Sum.inl _) (Sum.inl _) x = quotients i (suc (n + j)) .fst x
  expected (suc n) i j (Sum.inl _) (Sum.inr _) x = pt (S.Cell i (suc (n + j)))
  expected (suc n) i j (Sum.inr k) (Sum.inl _) x = pt (selected n (suc i) j k)
  expected (suc n) i j (Sum.inr k) (Sum.inr r) x = expected n (suc i) j k r x

  evaluate-cell : (n i j : ℕ) (k r : Slot n) (x : typ (V.Vertex n i j r))
    → ≃∙map (selected-equivalence n i j k) .fst (V.expected n i j k r x) ≡ expected n i j k r x
  evaluate-cell zero i j k r x = selected-cell-computation i j x
  evaluate-cell (suc n) i j (Sum.inl k) (Sum.inl r) x = selected-cell-computation i (suc (n + j)) x
  evaluate-cell (suc n) i j (Sum.inl k) (Sum.inr r) x = S.cell-equivalence i (suc (n + j)) .snd
  evaluate-cell (suc n) i j (Sum.inr k) (Sum.inl r) x = selected-equivalence n (suc i) j k .snd
  evaluate-cell (suc n) i j (Sum.inr k) (Sum.inr r) x = evaluate-cell n (suc i) j k r x

  computes : (n i j : ℕ) (k r : Slot n) (x : typ (V.Vertex n i j r))
    → layer-projection n i j k .fst (inr (V.inclusion n i j r .fst x)) ≡ expected n i j k r x
  computes n i j k r x = cong (λ u → u .fst (inr (V.inclusion n i j r .fst x))) (layer-square n i j k)
    ∙ cong (≃∙map (selected-equivalence n i j k) .fst) (V.computes n i j k r x)
    ∙ evaluate-cell n i j k r x
