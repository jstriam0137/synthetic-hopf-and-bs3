{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.FanData where

-- Whole colored incidence data, including every edge.  Ordinary
-- univalence transfers equivalence of the literal compression; the
-- only discarded fields are proofs in proposition-valued incidence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (isPropUnit*)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Physical.IncidenceFans as F
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R

record Data (V : Type₀) : Type₁ where
  field
    Corner Face Dart : Type₀
    corner : Dart → Corner
    face : Dart → Face
    corner-color : Corner → Bool ⊎ V
    side-color : Face → V
    incidence : (e : Dart) → F.Coordinates.incident (corner-color (corner e)) (side-color (face e))
open Data

module Drawing {V : Type₀} (D : Data V) where
  module G = F.Graph (corner D) (face D) (corner-color D) (side-color D) (incidence D)
    using (diagram; compress)
  diagram = G.diagram
  compress = G.compress

private
  incident-prop : {V : Type₀} → isSet V → (c : Bool ⊎ V) (f : V)
    → isProp (F.Coordinates.incident c f)
  incident-prop setV (inl b) f = isPropUnit*
  incident-prop setV (inr x) f = setV x f

module Relabel {V : Type₀} (setV : isSet V) (D E : Data V)
  (ec : Corner D ≃ Corner E) (ef : Face D ≃ Face E) (ee : Dart D ≃ Dart E)
  (corners : (e : Dart D) → ec .fst (corner D e) ≡ corner E (ee .fst e))
  (faces : (e : Dart D) → ef .fst (face D e) ≡ face E (ee .fst e))
  (corner-colors : (c : Corner D) → corner-color D c ≡ corner-color E (ec .fst c))
  (side-colors : (f : Face D) → side-color D f ≡ side-color E (ef .fst f)) where

  data-path : D ≡ E
  Corner (data-path i) = ua ec i
  Face (data-path i) = ua ef i
  Dart (data-path i) = ua ee i
  corner (data-path i) = ua→ {e = ee} {B = λ i → ua ec i}
    {f₀ = corner D} {f₁ = corner E} (λ e → ua-gluePath ec (corners e)) i
  face (data-path i) = ua→ {e = ee} {B = λ i → ua ef i}
    {f₀ = face D} {f₁ = face E} (λ e → ua-gluePath ef (faces e)) i
  corner-color (data-path i) = ua→ {e = ec} {B = λ _ → Bool ⊎ V}
    {f₀ = corner-color D} {f₁ = corner-color E} corner-colors i
  side-color (data-path i) = ua→ {e = ef} {B = λ _ → V}
    {f₀ = side-color D} {f₁ = side-color E} side-colors i
  incidence (data-path i) = isProp→PathP
    (λ i → isPropΠ λ e → incident-prop setV
      (corner-color (data-path i) (corner (data-path i) e))
      (side-color (data-path i) (face (data-path i) e)))
    (incidence D) (incidence E) i

  transfer : isEquiv (Drawing.compress D) → isEquiv (Drawing.compress E)
  transfer = subst (λ D → isEquiv (Drawing.compress D)) data-path
