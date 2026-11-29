{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FrameDimension where

-- Dimension of the actual frame space.  The vertex bound uses the native
-- closed-star/link comparison, while edge and chamber totals are finite
-- unions of the actual intrinsic circle directions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.S1 using (S¹)
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.FlagDimension as FD
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.FiniteDimensions as Finite
import SyntheticGeometry.FiniteVertexLinks as Links
import SyntheticGeometry.BS3.BundleDimension as Bundle
import SyntheticGeometry.BS3.AxisFrames as Intrinsic
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as A
import SyntheticGeometry.BS3.Octahedral.FrameOrientation as Orientation
import SyntheticGeometry.BS3.Octahedral.VertexStars as Stars
import SyntheticGeometry.BS3.Octahedral.FiniteFlagOrbits as Chambers
import SyntheticGeometry.BS3.Octahedral.FiniteEdgeOrbits as Edges
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates using (Presentation)

private
  variable ℓP ℓA ℓB ℓQ : Level
  associate : {I : Type ℓA} {B : I → Type ℓB} {Q : (i : I) → B i → Type ℓQ}
    → (Σ[ u ∈ Σ I B ] Q (u .fst) (u .snd)) ≃ (Σ[ i ∈ I ] Σ[ b ∈ B i ] Q i b)
  associate = isoToEquiv (iso (λ { ((i , b) , q) → i , b , q })
    (λ { (i , b , q) → (i , b) , q }) (λ _ → refl) (λ _ → refl))

Direction : (T : C.Base) → C.FlagFamily T → Type₀
Direction T = Intrinsic.Intrinsic.Direction (A.reflection T .fst)

module Cells = FD.FlagFrames C.Base Presentation Direction
  using (Corners; Edges; Faces; Total; dimension)

module VertexLinks = Links.Marked C.Base Presentation Stars.simple Stars.vertices-finite
  Edges.finite-edge-orbits Stars.label Stars.code
  (λ T v → Stars.certificate T v .fst) (λ T v → Stars.certificate T v .snd .fst)
  using (link-dimension)

abstract
  direction-circle : (T : C.Base) (x : C.FlagFamily T) → PT.∥ Direction T x ≃ S¹ ∥₁
  direction-circle T x = ST.rec (isProp→isSet PT.squash₁)
    (λ e → PT.∣ invEquiv e ∣₁) (Orientation.direction-orientation T x)

  direction-dimension : (T : C.Base) (x : C.FlagFamily T) → D.Dimension ℓP 1 (Direction T x)
  direction-dimension T x = Bundle.mere-circle-dimension (direction-circle T x)

  corner-dimension : D.Dimension ℓP 1 Cells.Corners
  corner-dimension = D.along-equiv
    (compEquiv associate (Σ-cong-equiv-snd λ T → Σ-cong-equiv-snd (Stars.direction T)))
    VertexLinks.link-dimension

  edge-dimension : D.Dimension ℓP 1 Cells.Edges
  edge-dimension = D.along-equiv associate
    (Finite.finite-sum Edges.finite-edge-orbits
      (λ { (T , e) → Direction T (P.realization-vertex (P.Presentation.target (Presentation T) e)) })
      1 (λ { (T , e) → direction-dimension T _ }))

  face-dimension : D.Dimension ℓP 1 Cells.Faces
  face-dimension = D.along-equiv associate
    (Finite.finite-sum Chambers.finite-chamber-orbits
      (λ { (T , c) → Direction T (P.realization-apex c) })
      1 (λ { (T , c) → direction-dimension T _ }))

  frame-dimension : D.Dimension ℓP 3 F.Frames
  frame-dimension = Cells.dimension (D.weaken (D.weaken corner-dimension))
    (D.weaken edge-dimension) face-dimension

-- These are the exact marked cell totals used by the cochain construction.
-- A finite marking changes neither the intrinsic direction nor its chart.
module FiniteMarks (M : C.Base → Type₀) (finite : (T : C.Base) → isFinSet (M T)) where
  Base = Σ C.Base M
  presentation : Base → P.Presentation ℓ-zero
  presentation (T , _) = Presentation T
  tangent : (t : Base) → P.Realization (presentation t) → Type₀
  tangent (T , _) = Direction T
  module Marked = FD.FlagFrames Base presentation tangent
    using (Corners; Edges; Faces; Total)

  private
    indices : (B : C.Base → Type₀)
      → (Σ[ u ∈ Σ C.Base B ] M (u .fst)) ≃ (Σ[ t ∈ Base ] B (t .fst))
    indices B = isoToEquiv (iso (λ { ((T , b) , m) → (T , m) , b })
      (λ { ((T , m) , b) → (T , b) , m }) (λ _ → refl) (λ _ → refl))
    total : (B : C.Base → Type₀) (Q : (T : C.Base) → B T → Type₀)
      → (Σ[ w ∈ (Σ[ T ∈ C.Base ] Σ[ b ∈ B T ] Q T b) ] M (w .fst))
        ≃ (Σ[ t ∈ Base ] Σ[ b ∈ B (t .fst) ] Q (t .fst) b)
    total B Q = isoToEquiv (iso (λ { ((T , b , q) , m) → (T , m) , b , q })
      (λ { ((T , m) , b , q) → (T , b , q) , m }) (λ _ → refl) (λ _ → refl))

  regions-finite : isFinSet (Σ[ t ∈ Base ] P.Presentation.Triangle (presentation t))
  regions-finite = EquivPresIsFinSet (indices (λ T → P.Presentation.Triangle (Presentation T)))
    (isFinSetΣ (_ , Chambers.finite-chamber-orbits) λ u → _ , finite (u .fst))

  edges-finite : isFinSet (Σ[ t ∈ Base ] P.Presentation.Edge (presentation t))
  edges-finite = EquivPresIsFinSet (indices (λ T → P.Presentation.Edge (Presentation T)))
    (isFinSetΣ (_ , Edges.finite-edge-orbits) λ u → _ , finite (u .fst))

  dim-v : D.Dimension ℓP 1 Marked.Corners
  dim-v = D.along-equiv
    (total (λ T → P.Presentation.Vertex (Presentation T)) (λ T v → Direction T (P.realization-vertex v)))
    (Finite.finite-cover (λ u → M (u .fst)) 1 (λ u → finite (u .fst)) corner-dimension)

  dim-e : D.Dimension ℓP 1 Marked.Edges
  dim-e = D.along-equiv
    (total (λ T → P.Presentation.Edge (Presentation T))
      (λ T e → Direction T (P.realization-vertex (P.Presentation.target (Presentation T) e))))
    (Finite.finite-cover (λ u → M (u .fst)) 1 (λ u → finite (u .fst)) edge-dimension)

  dim-f : D.Dimension ℓP 1 Marked.Faces
  dim-f = D.along-equiv
    (total (λ T → P.Presentation.Triangle (Presentation T)) (λ T c → Direction T (P.realization-apex c)))
    (Finite.finite-cover (λ u → M (u .fst)) 1 (λ u → finite (u .fst)) face-dimension)
