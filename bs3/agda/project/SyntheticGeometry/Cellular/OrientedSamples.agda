{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.OrientedSamples where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
import Cubical.HITs.S1 as C
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.TriangleIntegration as TI

private
  variable
    ℓA ℓB ℓC ℓI ℓCell ℓQ ℓZ : Level

Orientation : Type ℓA → Type ℓA
Orientation X = ST.∥ C.S¹ ≃ X ∥₂
acts : {X : Type ℓA} {Y : Type ℓB} → X ≃ Y → Orientation X → Orientation Y
acts e = ST.map (λ c → compEquiv c e)

acts-compose : {X : Type ℓA} {Y : Type ℓB} {Z : Type ℓC}
  (f : X ≃ Y) (g : Y ≃ Z) (o : Orientation X)
  → acts (compEquiv f g) o ≡ acts g (acts f o)
acts-compose f g = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
  (λ c → cong ST.∣_∣₂ (equivEq refl))

acts-id : {X : Type ℓA} (o : Orientation X) → acts (idEquiv X) o ≡ o
acts-id = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
  (λ c → cong ST.∣_∣₂ (equivEq refl))

along : {X : Type ℓA} (Q : X → Type ℓB) (ori : (x : X) → Orientation (Q x))
  {x y : X} (p : x ≡ y) → acts (substEquiv Q p) (ori x) ≡ ori y
along Q ori {x = x} p = J (λ y p → acts (substEquiv Q p) (ori x) ≡ ori y)
  (cong (λ e → acts e (ori x)) (equivEq (funExt transportRefl)) ∙ acts-id (ori x)) p

same : {X : Type ℓA} {Y : Type ℓB} (e : X ≃ Y) (a : C.S¹ ≃ X) (b : C.S¹ ≃ Y)
  → acts e ST.∣ a ∣₂ ≡ ST.∣ b ∣₂
  → PT.∥ ((x : C.S¹) → invEq b (fst e (fst a x)) ≡ x) ∥₁
same e a b p = PT.map (λ q x → cong (invEq b) (cong (λ c → fst c x) q) ∙ retEq b x)
  (Iso.fun ST.PathIdTrunc₀Iso p)

module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (ori : (t : I) (x : F.Realization (presentation t)) → Orientation (Q t x)) where
  module Cells (t : I) = F.Presentation (presentation t)
  module Geometry = FT.Flags I presentation Q
  EdgeIndices = Σ[ t ∈ I ] Cells.Edge t
  EdgeCharts = (e : EdgeIndices) → C.S¹ ≃ Q (fst e) (F.realization-vertex (Cells.target (fst e) (snd e)))

  module Charts (fc : Geometry.RegionCharts) (ec : EdgeCharts)
    (fo : (d : Geometry.Regions) → ST.∣ fc d ∣₂ ≡ ori (fst d) (F.realization-apex (snd d)))
    (eo : (e : EdgeIndices) → ST.∣ ec e ∣₂ ≡ ori (fst e)
      (F.realization-vertex (Cells.target (fst e) (snd e)))) where

    module Region (Z : Pointed ℓZ) (t : I) (d : Cells.Triangle t) where
      module TriangleGeometry = TI.Flags I presentation Q Z
      open TriangleGeometry using (GraphFiber)
      module Samples (k : TriangleGeometry.Graph.Edges) = TriangleGeometry.Triangle k t d
      initial = substEquiv (Q t) (sym (P.push (d , C.base)))
      first-path = F.edge {P = presentation t} (Cells.first t d)
      middle-path = F.edge {P = presentation t} (Cells.last t d)
      join₁ = cong (F.point {P = presentation t}) (Cells.endpoint₁₂ t d)
      join₂ = cong (F.point {P = presentation t}) (Cells.endpoint₂₃ t d)
      start-orientation : acts initial ST.∣ fc (t , d) ∣₂
        ≡ ori t (F.realization-vertex (Cells.source t (Cells.first t d)))
      start-orientation = cong (acts initial) (fo (t , d))
        ∙ along (Q t) (ori t) (sym (P.push (d , C.base)))

      -- Every sample is the literal sequential transport appearing in
      -- the checked boundary-word computation, including its connectors.
      first-coordinate = compEquiv initial (substEquiv (GraphFiber t) first-path)
      middle-coordinate = compEquiv (compEquiv first-coordinate (substEquiv (GraphFiber t) join₁))
        (substEquiv (GraphFiber t) middle-path)
      long-coordinate = compEquiv middle-coordinate (substEquiv (GraphFiber t) join₂)
      first-orientation : acts first-coordinate ST.∣ fc (t , d) ∣₂
        ≡ ori t (F.realization-vertex (Cells.target t (Cells.first t d)))
      first-orientation = acts-compose initial (substEquiv (GraphFiber t) first-path) ST.∣ fc (t , d) ∣₂
        ∙ cong (acts (substEquiv (GraphFiber t) first-path)) start-orientation
        ∙ along (GraphFiber t) (λ x → ori t (P.inl x)) first-path
      before-middle-orientation : acts (compEquiv first-coordinate (substEquiv (GraphFiber t) join₁))
        ST.∣ fc (t , d) ∣₂ ≡ ori t (F.realization-vertex (Cells.source t (Cells.last t d)))
      before-middle-orientation = acts-compose first-coordinate (substEquiv (GraphFiber t) join₁) ST.∣ fc (t , d) ∣₂
        ∙ cong (acts (substEquiv (GraphFiber t) join₁)) first-orientation
        ∙ along (GraphFiber t) (λ x → ori t (P.inl x)) join₁
      middle-orientation : acts middle-coordinate ST.∣ fc (t , d) ∣₂
        ≡ ori t (F.realization-vertex (Cells.target t (Cells.last t d)))
      middle-orientation = acts-compose (compEquiv first-coordinate (substEquiv (GraphFiber t) join₁))
          (substEquiv (GraphFiber t) middle-path) ST.∣ fc (t , d) ∣₂
        ∙ cong (acts (substEquiv (GraphFiber t) middle-path)) before-middle-orientation
        ∙ along (GraphFiber t) (λ x → ori t (P.inl x)) middle-path
      long-orientation : acts long-coordinate ST.∣ fc (t , d) ∣₂
        ≡ ori t (F.realization-vertex (Cells.target t (Cells.long t d)))
      long-orientation = acts-compose middle-coordinate (substEquiv (GraphFiber t) join₂) ST.∣ fc (t , d) ∣₂
        ∙ cong (acts (substEquiv (GraphFiber t) join₂)) middle-orientation
        ∙ along (GraphFiber t) (λ x → ori t (P.inl x)) join₂

      first : (k : TriangleGeometry.Graph.Edges) → PT.∥ ((q : C.S¹)
        → invEq (ec (t , Cells.first t d)) (Samples.first-sample k (Samples.start k (fst (fc (t , d)) q))) ≡ q) ∥₁
      first k = same first-coordinate (fc (t , d)) (ec (t , Cells.first t d))
        (first-orientation ∙ sym (eo (t , Cells.first t d)))
      middle : (k : TriangleGeometry.Graph.Edges) → PT.∥ ((q : C.S¹)
        → invEq (ec (t , Cells.last t d)) (Samples.middle-sample k (Samples.start k (fst (fc (t , d)) q))) ≡ q) ∥₁
      middle k = same middle-coordinate (fc (t , d)) (ec (t , Cells.last t d))
        (middle-orientation ∙ sym (eo (t , Cells.last t d)))
      last : (k : TriangleGeometry.Graph.Edges) → PT.∥ ((q : C.S¹)
        → invEq (ec (t , Cells.long t d)) (Samples.long-sample k (Samples.start k (fst (fc (t , d)) q))) ≡ q) ∥₁
      last k = same long-coordinate (fc (t , d)) (ec (t , Cells.long t d))
        (long-orientation ∙ sym (eo (t , Cells.long t d)))
