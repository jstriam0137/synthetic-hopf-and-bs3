{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Layer
import HopfInvariantOne.Geometry.StaircaseLayerCohomologySum as Read
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.StaircaseIncidenceSum as Sum
import HopfInvariantOne.Geometry.NaturalSmashTotalChart as Local

private
  wedge : ∀ {ℓ} {A B A' B' : Pointed ℓ} → A ≃∙ A' → B ≃∙ B' → (A ⋁∙ₗ B) ≃∙ (A' ⋁∙ₗ B')
  wedge {A = A} {B} {A'} {B'} e d = isoToEquiv
    (pushoutIso (λ (_ : Unit) → pt A) (λ (_ : Unit) → pt B) (λ (_ : Unit) → pt A') (λ (_ : Unit) → pt B')
      (idEquiv _) (e .fst) (d .fst) (funExt λ _ → e .snd) (funExt λ _ → d .snd)) , cong inl (e .snd)

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  grid = Grid.smashGrid F G f g
  module L = Layer.Construction grid
  module J (i j : ℕ) = Local.At (f i) (g j)
  Wedge : ℕ → ℕ → ℕ → Pointed ℓ
  Wedge zero i j = J.T i j
  Wedge (suc n) i j = J.T i (suc (n + j)) ⋁∙ₗ Wedge n (suc i) j
  cells : (n i j : ℕ) → L.L.WedgeLayers n i j ≃∙ Wedge n i j
  cells zero i j = J.single-factors i j
  cells (suc n) i j = wedge (J.single-factors i (suc (n + j))) (cells n (suc i) j)
  layer : (n i j : ℕ) → cofib∙ (L.V.step n i j .fst) ≃∙ Wedge n i j
  layer n i j = compEquiv∙ (L.L.equivalence n i j) (cells n i j)
  factor : (n i j : ℕ) → Layer.Slot n → Pointed ℓ
  factor zero i j _ = J.T i j
  factor (suc n) i j (left tt) = J.T i (suc (n + j))
  factor (suc n) i j (right k) = factor n (suc i) j k
  slot : (n i j : ℕ) (k : Layer.Slot n) → L.selected n i j k ≃∙ factor n i j k
  slot zero i j tt = J.single-factors i j
  slot (suc n) i j (left tt) = J.single-factors i (suc (n + j))
  slot (suc n) i j (right k) = slot n (suc i) j k
  project : (n i j : ℕ) (k : Layer.Slot n) → cofib∙ (L.V.step n i j .fst) →∙ factor n i j k
  project n i j k = ≃∙map (slot n i j k) ∘∙ L.layer-projection n i j k
  module Cohomology (R : AbGroup ℓ) (d n i j : ℕ) where
    module U = Read.At.On grid R d n i j
    module H = Exact.Functor R d
    private
      pull : {X Y : Pointed ℓ} → X →∙ Y → coHomRed d R Y → coHomRed d R X
      pull = coHomFun∙ {G = R} d
    values : coHomRed d R U.layer → (k : Layer.Slot n) → coHomRed d R (factor n i j k)
    values x k = pull (≃∙map (invEquiv∙ (slot n i j k))) (U.values x k)
    reconstruct : (x : coHomRed d R U.layer) → Sum.Sum.total (coHomRedGr d R U.layer) n
      (λ k → pull (project n i j k) (values x k)) ≡ x
    reconstruct x = cong (Sum.Sum.total (coHomRedGr d R U.layer) n) (funExt summand) ∙ U.layer-sum x
      where
      summand : (k : Layer.Slot n) → pull (project n i j k) (values x k) ≡ pull (L.layer-projection n i j k) (U.values x k)
      summand k = sym (H.compose p h (values x k))
        ∙ cong (pull p) (H.compose h b (U.values x k) ∙ cong (λ t → pull t (U.values x k)) (≃∙→ret/sec∙ e .fst) ∙ H.identity _ (U.values x k))
        where
        e = slot n i j k
        h = ≃∙map e
        b = ≃∙map (invEquiv∙ e)
        p = L.layer-projection n i j k
