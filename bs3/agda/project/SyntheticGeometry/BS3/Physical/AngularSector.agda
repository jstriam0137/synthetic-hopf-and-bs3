{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.AngularSector where

-- Coherent radial data on a full angular subgraph. Reindexing transports
-- the entire record along the ordinary univalent graph diagram, including
-- its edge squares; no uniqueness of paths in the target is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.MappingPaths as Mapping
open import SyntheticGeometry.BS3.Cellular.GraphRelabelling

record Sector {ℓ ℓY ℓM : Level} {Y : Type ℓY}
  (D : Diagram ℓ) (read : Realization D → Y) (north : Y)
  : Type (ℓ-max (ℓ-max ℓ ℓY) (ℓ-suc ℓM)) where
  field
    member : Vertices D → Type ℓM
    member-prop : (v : Vertices D) → isProp (member v)
    radius : (v : Vertices D) → member v → north ≡ read (G.vertex v)
    commute : (e : Edges D) (a : member (source D e)) (b : member (target D e))
      → radius (source D e) a ∙ cong read (G.edge e) ≡ radius (target D e) b
open Sector public

along : {ℓ ℓY ℓM : Level} {Y : Type ℓY} {D : Diagram ℓ}
  {read new : Realization D → Y} {north : Y}
  → ((x : Realization D) → read x ≡ new x)
  → Sector {ℓM = ℓM} D read north → Sector D new north
along h c = subst (λ f → Sector _ f _) (funExt h) c

module Reindex {ℓ ℓY ℓM : Level} {Y : Type ℓY} {D E : Diagram ℓ}
  (p : D ≡ E) (old : Realization D → Y) (new : Realization E → Y)
  (same : (x : Realization D) → new (transport (cong Realization p) x) ≡ old x)
  (north : Y) (c : Sector {ℓM = ℓM} D old north) where

  read-path : PathP (λ i → Realization (p i) → Y) old new
  read-path = Mapping.decode (cong Realization p) old new same

  pushed : Sector E new north
  pushed = transport (λ i → Sector (p i) (read-path i) north) c

  whole-path : PathP (λ i → Sector (p i) (read-path i) north) c pushed
  whole-path = transport-filler (λ i → Sector (p i) (read-path i) north) c

  member-path : {v : Vertices D} {w : Vertices E}
    → PathP (λ i → Vertices (p i)) v w → member c v ≡ member pushed w
  member-path q i = member (whole-path i) (q i)

  put : {v : Vertices D} {w : Vertices E}
    → PathP (λ i → Vertices (p i)) v w → member c v → member pushed w
  put q = transport (member-path q)

module Push {ℓ ℓY ℓM : Level} {Y : Type ℓY} (D E : Diagram ℓ)
  (vertices : Vertices D ≃ Vertices E) (edges : Edges D ≃ Edges E)
  (left : (e : Edges D) → vertices .fst (source D e) ≡ source E (edges .fst e))
  (right : (e : Edges D) → vertices .fst (target D e) ≡ target E (edges .fst e))
  (old : Realization D → Y) (new : Realization E → Y)
  (north : Y) (c : Sector {ℓM = ℓM} D old north) where
  module Change = Relabel D E vertices edges left right
    using (diagram-path; equivalence; transport-beta)
  module Given (same : (x : Realization D) → new (Change.equivalence .fst x) ≡ old x) where
    module Transported = Reindex Change.diagram-path old new
      (λ x → cong new (Change.transport-beta x) ∙ same x) north c
      using (pushed; member-path; put)
    sector : Sector E new north
    sector = Transported.pushed
    put : (v : Vertices D) → member c v → member sector (vertices .fst v)
    put v = Transported.put (ua-gluePath vertices refl)
    membership : (v : Vertices D) → member c v ≃ member sector (vertices .fst v)
    membership v = pathToEquiv (Transported.member-path (ua-gluePath vertices refl))
