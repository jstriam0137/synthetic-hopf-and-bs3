{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.FiniteVertexLinks where

-- The graph of all vertex links has finite node and edge totals because
-- its nodes are directed original edges and its arcs are finitely marked
-- original edges.  This retains the actual dependent link family.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
open import Cubical.Data.Sum using (inr; isSet⊎)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors
open import Cubical.Functions.Fibration using (totalEquiv)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.HomotopyDimension as D
open import SyntheticGeometry.FiniteDimensions
import SyntheticGeometry.VertexLinks as K

private
  variable ℓI ℓP : Level

module GraphFamily (I : Type ℓI) (V E : I → Type₀)
  (l r : (t : I) → E t → V t) (finite-V : isFinSet (Σ I V)) (finite-E : isFinSet (Σ I E)) where
  Total = Σ[ t ∈ I ] G.Graph (V t) (E t) (l t) (r t)

  dimension : D.Dimension ℓP 1 Total
  dimension P connected = PT.rec PT.squash₁ build
    (D.weaken (finite-dimension finite-V) (λ { (t , v) → P (t , G.vertex v) })
      (λ { (t , v) → connected (t , G.vertex v) }))
    where
    build : ((u : Σ I V) → P (u .fst , G.vertex (u .snd))) → PT.∥ ((z : Total) → P z) ∥₁
    build points = PT.map assemble
      (finite-dimension finite-E Matching matching-connected)
      where
      Matching : Σ I E → Type _
      Matching (t , e) = PathP (λ i → P (t , G.edge e i)) (points (t , l t e)) (points (t , r t e))
      matching-connected : (u : Σ I E) → isConnected 1 (Matching u)
      matching-connected (t , e) = isConnectedPathP 1 (connected (t , G.vertex (r t e))) _ _
      assemble : ((u : Σ I E) → Matching u) → (z : Total) → P z
      assemble paths (t , G.vertex v) = points (t , v)
      assemble paths (t , G.edge e i) = paths (t , e) i

module Marked (I : Type ℓI) (P : I → F.Presentation ℓ-zero)
  (simple : (t : I) → K.simple (P t))
  (finite-vertices : (t : I) → isFinSet (F.Presentation.Vertex (P t)))
  (finite-edges : isFinSet (Σ[ t ∈ I ] F.Presentation.Edge (P t)))
  (label : (t : I) → F.Presentation.Vertex (P t) → F.Presentation.Vertex (P t) → C.cap_label Bool)
  (code : (t : I) (v : F.Presentation.Vertex (P t)) → K.coding (P t) v (label t v))
  (edge-ok : (t : I) (v : F.Presentation.Vertex (P t)) → K.edge-fit (P t) (label t v))
  (face-ok : (t : I) (v : F.Presentation.Vertex (P t)) → K.face-fit (P t) (label t v)) where

  set-vertices : (t : I) → isSet (F.Presentation.Vertex (P t))
  set-vertices t = isFinSet→isSet (finite-vertices t)
  module Sort (t : I) (v : F.Presentation.Vertex (P t)) = C.Sorted isSetBool
    (P t) (set-vertices t) (label t v) (edge-ok t v) (face-ok t v)

  Markings = Σ[ t ∈ I ] F.Presentation.Vertex (P t)
  nodes arcs : Markings → Type₀
  nodes (t , v) = Sort.Vertices.zero t v
  arcs (t , v) = Sort.Edges.zero t v

  local-nodes : (t : I)
    → (Σ[ v ∈ F.Presentation.Vertex (P t) ] Sort.Vertices.zero t v)
      ≃ (F.Presentation.Edge (P t) × Bool)
  local-nodes t = compEquiv
    (Σ-cong-equiv-snd λ v → Σ-cong-equiv-snd λ w → propBiimpl→Equiv
      (isSet⊎ isSetBool isSetUnit _ _) (simple t v w) (code t v .snd w .fst) (code t v .snd w .snd))
    (compEquiv (isoToEquiv reassociate) (invEquiv (totalEquiv (K.ends (P t)))))
    where
    reassociate : Iso (Σ[ v ∈ F.Presentation.Vertex (P t) ] Σ[ w ∈ F.Presentation.Vertex (P t) ] K.incident (P t) v w)
      (Σ[ u ∈ (F.Presentation.Vertex (P t) × F.Presentation.Vertex (P t)) ] fiber (K.ends (P t)) u)
    Iso.fun reassociate (v , w , h) = (v , w) , h
    Iso.inv reassociate ((v , w) , h) = v , w , h
    Iso.sec reassociate _ = refl
    Iso.ret reassociate _ = refl

  total-nodes : (Σ Markings nodes) ≃ ((Σ[ t ∈ I ] F.Presentation.Edge (P t)) × Bool)
  total-nodes = compEquiv (isoToEquiv left-associate)
    (compEquiv (Σ-cong-equiv-snd local-nodes) (isoToEquiv right-associate))
    where
    left-associate : Iso (Σ Markings nodes)
      (Σ[ t ∈ I ] Σ[ v ∈ F.Presentation.Vertex (P t) ] Sort.Vertices.zero t v)
    Iso.fun left-associate ((t , v) , n) = t , v , n
    Iso.inv left-associate (t , v , n) = (t , v) , n
    Iso.sec left-associate _ = refl
    Iso.ret left-associate _ = refl
    right-associate : Iso (Σ[ t ∈ I ] (F.Presentation.Edge (P t) × Bool))
      ((Σ[ t ∈ I ] F.Presentation.Edge (P t)) × Bool)
    Iso.fun right-associate (t , e , b) = (t , e) , b
    Iso.inv right-associate ((t , e) , b) = t , e , b
    Iso.sec right-associate _ = refl
    Iso.ret right-associate _ = refl

  nodes-finite : isFinSet (Σ Markings nodes)
  nodes-finite = EquivPresIsFinSet (invEquiv total-nodes)
    (isFinSet× (_ , finite-edges) (Bool , isFinSetBool))

  private
    ArcCoordinates = Σ[ d ∈ (Σ[ t ∈ I ] F.Presentation.Edge (P t)) ]
      Σ[ v ∈ F.Presentation.Vertex (P (d .fst)) ] Sort.edge-label (d .fst) v (d .snd) ≡ inr tt
    arc-coordinates-finite : isFinSet ArcCoordinates
    arc-coordinates-finite = isFinSetΣ (_ , finite-edges) λ d → _ ,
      isFinSetΣ (_ , finite-vertices (d .fst)) λ v → _ ,
        isFinSet≡ (_ , isFinSet⊎ (Bool , isFinSetBool) (Unit , isFinSetUnit)) _ _
    arc-coordinates : ArcCoordinates ≃ Σ Markings arcs
    arc-coordinates = isoToEquiv isom
      where
      isom : Iso ArcCoordinates (Σ Markings arcs)
      Iso.fun isom ((t , e) , v , p) = (t , v) , e , p
      Iso.inv isom ((t , v) , e , p) = (t , e) , v , p
      Iso.sec isom _ = refl
      Iso.ret isom _ = refl

  arcs-finite : isFinSet (Σ Markings arcs)
  arcs-finite = EquivPresIsFinSet arc-coordinates arc-coordinates-finite

  link-dimension : D.Dimension ℓP 1 (Σ[ m ∈ Markings ] Sort.Equator (m .fst) (m .snd))
  link-dimension = GraphFamily.dimension Markings nodes arcs
    (λ { (t , v) → Sort.left t v }) (λ { (t , v) → Sort.right t v }) nodes-finite arcs-finite
