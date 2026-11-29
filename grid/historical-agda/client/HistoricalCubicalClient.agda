{-# OPTIONS --safe --cubical #-}
module HistoricalCubicalClient where
import CellularCoverStep
open import ConnectedCircleSections036 using (circleSectionIso; circleSectionConnected)
open import TorusSections public using (torusSectionConnected)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.S1 using (S¹; base; loop)

circleSections : (P : S¹ → Type₀) → Iso ((x : S¹) → P x) (Σ[ b ∈ P base ] PathP (λ i → P (loop i)) b b)
circleSections = circleSectionIso

import IndexedCellularGluing as A
import IndexedGraphGluing as G
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Data.Nat using (ℕ)
open import TorusSections using (Torus; fiberBound)
open import FiniteCubicalExamples as Cells

asEquivalence : {X Y : Type₀} → A.TwoSidedEquivalence X Y → X ≃ Y
asEquivalence e = isoToEquiv (iso (A.forward e) (A.backward e) (A.section e) (A.retraction e))

module Attachments {X B D : Type₀} (ι : B → D)
  (L R : Type₀) (α : L → B → X) (β : R → B → X) where
  private module U = A.AttachmentGluing ι L R α β
  gluing : U.Glued ≃ U.Joined
  gluing = asEquivalence U.attachment-gluing

module Graphs (C VL VR : Type₀)
  (EL : (C G.⊎ VL) → (C G.⊎ VL) → Type₀)
  (ER : (C G.⊎ VR) → (C G.⊎ VR) → Type₀) where
  private module U = G.GraphCover C VL VR EL ER
  gluing : U.GluedGraph ≃ U.WholeGraph
  gluing = asEquivalence U.graph-cover-gluing

module Extension {ℓ : Level} {Y : Type ℓ} (f : Cells.Disk2 → Y) (end : Cells.Boundary2 → Y)
  (on-boundary : (b : Cells.Boundary2) → f (Cells.inc b) ≡ end b) where
  private module E = Cells.SquareExtension f end on-boundary
  extension-with-history :
    Σ[ g ∈ (Cells.Disk2 → Y) ] Σ[ H ∈ ((x : Cells.Disk2) → f x ≡ g x) ]
    Σ[ r ∈ ((b : Cells.Boundary2) → g (Cells.inc b) ≡ end b) ]
      ((b : Cells.Boundary2) → PathP (λ i → f (Cells.inc b) ≡ r b i) (H (Cells.inc b)) (on-boundary b))
  extension-with-history = E.g , E.H , E.restriction-g , E.restriction-H

module Cover (AL A0 AR SL S0 SR B D : Type₀) (baseL : A0 → AL) (baseR : A0 → AR)
  (indexL : S0 → SL) (indexR : S0 → SR) (inc : B → D)
  (αL : SL → B → AL) (α0 : S0 → B → A0) (αR : SR → B → AR)
  (hL : (s : S0) (b : B) → αL (indexL s) b ≡ baseL (α0 s b))
  (hR : (s : S0) (b : B) → αR (indexR s) b ≡ baseR (α0 s b)) where
  private module U = CellularCoverStep.CoverStep AL A0 AR SL S0 SR B D baseL baseR indexL indexR inc αL α0 αR hL hR
  interchange : U.AttachmentCover ≃ U.SingleAttachment
  interchange = isoToEquiv U.cellular-cover-step

finite-torus-sections : (d n : ℕ) (P : Torus d → Type₀) →
  ((x : Torus d) → isConnected (fiberBound d n) (P x)) →
  isConnected n ((x : Torus d) → P x)
finite-torus-sections = torusSectionConnected

import NativePushoutProductHomotopy as PH
open import Cubical.Foundations.Equiv using (compEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (invIso)

module PushoutProducts {A B C A′ B′ C′ Z : Type₀}
  (f : A → B) (g : A → C) (f′ : A′ → B′) (g′ : A′ → C′) where
  module H = PH.Product {Z = Z} f g f′ g′
  module R = H.R

  maps : (R.P → R.Q → Z) ≃ R.Data
  maps = isoToEquiv R.product-recursion-iso

  homotopies : (d e : R.Data) → H.Comparison d e ≃
    ((x : R.P) (y : R.Q) → R.realize d x y ≡ R.realize e x y)
  homotopies d e = compEquiv (isoToEquiv (H.comparison-iso d e))
    (compEquiv (congEquiv (isoToEquiv (invIso R.product-recursion-iso)))
      (isoToEquiv (iso (λ p x y i → p i x y) (λ h i x y → h x y i)
        (λ _ → refl) (λ _ → refl))))
