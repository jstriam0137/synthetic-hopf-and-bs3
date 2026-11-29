{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SharedAngularCode where

-- Vertex codes and their complete sector calibration travel with the
-- same ordinary-univalent graph/read path as AngularSector itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.AngularSector as A
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.MappingPaths as Mapping

Code : {V : Type} (D : R.Diagram ℓ-zero) (read : R.Realization D → Jn.join Bool V) → Type
Code {V} D read = (v : R.Vertices D) → Σ[ tag ∈ Bool ⊎ V ] (read (G.vertex v) ≡ Fan.Coordinates.ray tag)

Valid : {V : Type} (D : R.Diagram ℓ-zero) (read : R.Realization D → Jn.join Bool V)
  → Code D read → (n : Bool) → A.Sector {ℓM = ℓ-zero} D read (Jn.inl n) → Type
Valid D read code n sector = (v : R.Vertices D) (m : A.member sector v)
  → Σ[ w ∈ Fan.Coordinates.member n (code v .fst) ]
    (A.radius sector v m ∙ code v .snd ≡ Fan.Coordinates.spoke n (code v .fst) w)

module Reindex {V : Type} {D E : R.Diagram ℓ-zero} (p : D ≡ E)
  (old : R.Realization D → Jn.join Bool V) (new : R.Realization E → Jn.join Bool V)
  (same : (x : R.Realization D) → new (transport (cong R.Realization p) x) ≡ old x)
  (initial : Code D old) where
  read-path : PathP (λ i → R.Realization (p i) → Jn.join Bool V) old new
  read-path = Mapping.decode (cong R.Realization p) old new same
  abstract
    code : Code E new
    code = transport (λ i → Code (p i) (read-path i)) initial
    whole-path : PathP (λ i → Code (p i) (read-path i)) initial code
    whole-path = transport-filler (λ i → Code (p i) (read-path i)) initial
  label-path : {v : R.Vertices D} {w : R.Vertices E}
    → PathP (λ i → R.Vertices (p i)) v w → initial v .fst ≡ code w .fst
  label-path q i = whole-path i (q i) .fst
  point-path : {v : R.Vertices D} {w : R.Vertices E}
    → PathP (λ i → R.Vertices (p i)) v w
    → PathP (λ i → R.Realization (p i)) (G.vertex v) (G.vertex w)
  point-path q i = G.vertex (q i)
  reading : {v : R.Vertices D} {w : R.Vertices E}
    (q : PathP (λ i → R.Vertices (p i)) v w)
    → same (G.vertex v) ∙ initial v .snd
      ≡ cong new (fromPathP (point-path q))
        ∙ (code w .snd ∙ cong Fan.Coordinates.ray (sym (label-path q)))
  reading {v = v} {w = w} q =
    cong (_∙ initial v .snd) (sym (cong (λ h → h (G.vertex v))
      (Mapping.decode-beta (cong R.Realization p) old new same)))
    ∙ cong (Mapping.forward (cong R.Realization p) old new read-path (G.vertex v) ∙_)
        (rUnit (initial v .snd))
    ∙ Mapping.marked-naturality (cong R.Realization p) read-path (point-path q)
      (λ i → whole-path i (q i) .snd
        ∙ cong Fan.Coordinates.ray (λ j → whole-path (i ∧ ~ j) (q (i ∧ ~ j)) .fst))
  module Sector (n : Bool) (sector : A.Sector {ℓM = ℓ-zero} D old (Jn.inl n)) where
    module Moved = A.Reindex p old new same (Jn.inl n) sector using (pushed; whole-path)
    valid : Valid D old initial n sector → Valid E new code n Moved.pushed
    valid proof = transport (λ i → Valid (p i) (read-path i) (whole-path i) n (Moved.whole-path i)) proof

module Push {V : Type} (D E : R.Diagram ℓ-zero)
  (vertices : R.Vertices D ≃ R.Vertices E) (edges : R.Edges D ≃ R.Edges E)
  (left : (e : R.Edges D) → vertices .fst (R.source D e) ≡ R.source E (edges .fst e))
  (right : (e : R.Edges D) → vertices .fst (R.target D e) ≡ R.target E (edges .fst e))
  (old : R.Realization D → Jn.join Bool V) (new : R.Realization E → Jn.join Bool V)
  (initial : Code D old) where
  module Change = R.Relabel D E vertices edges left right
    using (diagram-path; equivalence; transport-beta; vertex-beta; vertex-transport)
  module Given (same : (x : R.Realization D) → new (Change.equivalence .fst x) ≡ old x) where
    module Transported = Reindex Change.diagram-path old new
      (λ x → cong new (Change.transport-beta x) ∙ same x) initial
      using (code; label-path; reading; module Sector)
    code : Code E new
    code = Transported.code
    labels : (v : R.Vertices D) → code (vertices .fst v) .fst ≡ initial v .fst
    labels v = sym (Transported.label-path (ua-gluePath vertices refl))
    reading : (v : R.Vertices D)
      → same (G.vertex v) ∙ initial v .snd
        ≡ cong new (Change.vertex-beta v)
          ∙ (code (vertices .fst v) .snd ∙ cong Fan.Coordinates.ray (labels v))
    reading v = invEq (congEquiv (compPathlEquiv q))
      (assoc q (same (G.vertex v)) (initial v .snd)
        ∙ Transported.reading (ua-gluePath vertices refl)
        ∙ cong (λ h → cong new h ∙ (code (vertices .fst v) .snd ∙ cong Fan.Coordinates.ray (labels v)))
            (sym (Change.vertex-transport v))
        ∙ cong (_∙ (code (vertices .fst v) .snd ∙ cong Fan.Coordinates.ray (labels v)))
            (cong-∙ new (Change.transport-beta (G.vertex v)) (Change.vertex-beta v))
        ∙ sym (assoc q (cong new (Change.vertex-beta v))
            (code (vertices .fst v) .snd ∙ cong Fan.Coordinates.ray (labels v))))
      where q = cong new (Change.transport-beta (G.vertex v))
    module Sector (n : Bool) (sector : A.Sector {ℓM = ℓ-zero} D old (Jn.inl n)) where
      module Moved = A.Push.Given D E vertices edges left right old new (Jn.inl n) sector same using (sector)
      valid : Valid D old initial n sector → Valid E new code n Moved.sector
      valid = Transported.Sector.valid n sector
