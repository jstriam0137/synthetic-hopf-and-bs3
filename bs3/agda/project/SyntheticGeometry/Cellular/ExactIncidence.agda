{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.ExactIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath; compPathrEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinSet)
import Cubical.Data.FinSet.FiniteChoice as FC
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; EH)
import Cubical.HITs.S1 as C
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.BoundaryCochains as BC
import SyntheticGeometry.Cellular.CirclePairing as CP
import SyntheticGeometry.Cellular.OrientedSamples as OS
import SyntheticGeometry.Cellular.GraphNormalization as GN
import SyntheticGeometry.Cellular.CellularIncidence as CI

private
  variable
    ℓI ℓCell ℓQ ℓX : Level

wave-faithful : {X : Pointed ℓX} (a b : typ (Ω (Ω X)))
  → ((t : C.S¹) → CP.wave a t ≡ CP.wave b t) → a ≡ b
wave-faithful {X = X} a b h = sym (retEq e a) ∙ cong (invEq e) relation ∙ retEq e b
  where
  e = compPathrEquiv (h C.base)
  relation : a ∙ h C.base ≡ b ∙ h C.base
  relation = Square→compPath (λ i j → h (C.loop i) j) ∙ EH {A = X} 0 (h C.base) b

module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (ori : (t : I) (x : F.Realization (presentation t)) → OS.Orientation (Q t x)) where
  module Incidence = CI.Flags I presentation Q ori
  module Geometry = FT.Flags I presentation Q
  module Cells (t : I) = F.Presentation (presentation t)

  module Charts (fc : Geometry.RegionCharts) (ec : Incidence.Orientations.EdgeCharts)
    (fo : (d : Geometry.Regions) → ST.∣ fc d ∣₂ ≡ ori (fst d) (F.realization-apex (snd d)))
    (eo : (e : Incidence.Orientations.EdgeIndices) → ST.∣ ec e ∣₂ ≡ ori (fst e)
      (F.realization-vertex (Cells.target (fst e) (snd e)))) (X : Pointed ℓX)
    (dv : D.Dimension ℓX 1 Geometry.Frame.Corners)
    (df : D.Dimension ℓX 1 Geometry.Frame.Faces)
    (finite-regions : isFinSet Geometry.Regions)
    (connected : isConnected 3 (typ (Ω X))) where
    module Cochains = Incidence.Charts fc ec fo eo X
    module W = Cochains.Waves
    module Graph = GN.Graph I presentation (λ t x → Q t (P.inl x)) (Ω X)
    open Cochains using (Faces; Sides; realize; splice)

    exact : (a b : Faces) → realize a ≡ realize b
      → PT.∥ (Σ[ m ∈ Sides ] a ≡ splice m b) ∥₁
    exact a b p = PT.rec PT.squash₁
      (λ nz → PT.rec PT.squash₁ (λ { (w , nw) → finish nz w nw })
        (Graph.complete dv connected u))
      (BC.dimension-null 1 df (Ω X) connected z)
      where
      chart = W.Boundary.total-chart
      pg : W.N.cocycle (W.raw a) ≡ W.N.cocycle (W.raw b)
      pg = funExt λ x → cong (W.N.cocycle (W.raw a)) (sym (secEq chart x))
        ∙ funExt⁻ p (invEq chart x) ∙ cong (W.N.cocycle (W.raw b)) (secEq chart x)
      gauge = W.N.path-gauge (W.raw a) (W.raw b) pg
      u = fst gauge
      z = fst (snd gauge)
      h = snd (snd gauge)

      finish : ((λ _ → refl) ≡ z) → (w : Graph.Edges) → Graph.realize w ≡ u
        → PT.∥ (Σ[ m ∈ Sides ] a ≡ splice m b) ∥₁
      finish nz w nw = PT.map assemble
        (FC.choice (Geometry.Regions , finite-regions) _ (Cochains.boundary-value m))
        where
        m : Sides
        m (t , e) q = w t e (fst (ec (t , e)) q)
        ew : Cochains.edge-weights m ≡ w
        ew = funExt λ t → funExt λ e → funExt λ q → cong (w t e) (secEq (ec (t , e)) q)
        gu : Cochains.graph-field m ≡ u
        gu = cong Graph.realize ew ∙ nw
        assemble : ((d : Geometry.Regions) (x : C.S¹ × C.S¹)
          → Cochains.graph-field m (W.Boundary.source (fst (Geometry.torus-chart fc) (d , x)))
            ≡ CP.value (Cochains.differential m d) x)
          → Σ[ m ∈ Sides ] a ≡ splice m b
        assemble readback = m , funExt λ d → funExt λ q → wave-faithful (a d q) (splice m b d q)
          (λ theta → at d (theta , q))
          where
          at : (d : Geometry.Regions) (x : C.S¹ × C.S¹)
            → CP.value (a d) x ≡ CP.value (splice m b d) x
          at d (theta , q) = sym (W.raw-beta a d (theta , q))
            ∙ rUnit (W.raw a r)
            ∙ cong (W.raw a r ∙_) (funExt⁻ nz (W.Boundary.target r))
            ∙ h r
            ∙ cong₂ _∙_ (sym (funExt⁻ gu (W.Boundary.source r))) (W.raw-beta b d (theta , q))
            ∙ cong (_∙ CP.value (b d) (theta , q)) (readback d (theta , q))
            ∙ sym (CP.wave-sum (Cochains.differential m d q) (b d q) theta)
            where
            r = fst (Geometry.torus-chart fc) (d , (theta , q))
