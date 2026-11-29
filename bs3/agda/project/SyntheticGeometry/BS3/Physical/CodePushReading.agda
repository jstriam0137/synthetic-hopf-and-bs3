{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CodePushReading where

-- The complete reading carried by the existing ordinary-univalent
-- code push, after cancelling its specified vertex transport path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.SharedAngularCode as C
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.CodeReadings as Paths

module Push {V : Type} (D E : R.Diagram ℓ-zero)
  (vertices : R.Vertices D ≃ R.Vertices E) (edges : R.Edges D ≃ R.Edges E)
  (left : (e : R.Edges D) → vertices .fst (R.source D e) ≡ R.source E (edges .fst e))
  (right : (e : R.Edges D) → vertices .fst (R.target D e) ≡ R.target E (edges .fst e))
  (old : R.Realization D → Jn.join Bool V) (new : R.Realization E → Jn.join Bool V)
  (initial : C.Code D old) where
  module Change = R.Relabel D E vertices edges left right using (equivalence; vertex-beta)
  module Given (same : (x : R.Realization D) → new (Change.equivalence .fst x) ≡ old x) where
    module Pushed = C.Push.Given D E vertices edges left right old new initial same using (code; labels; reading)
    open Pushed public using (code; labels)
    value-change : (v : R.Vertices D) → new (G.vertex (vertices .fst v)) ≡ old (G.vertex v)
    value-change v = sym (cong new (Change.vertex-beta v)) ∙ same (G.vertex v)
    abstract
      reading-value : (v : R.Vertices D)
        → value-change v ∙ initial v .snd
          ≡ code (vertices .fst v) .snd ∙ cong Fan.Coordinates.ray (labels v)
      reading-value v = Paths.remove-edge (cong new (Change.vertex-beta v)) (same (G.vertex v))
        (initial v .snd) (code (vertices .fst v) .snd) (cong Fan.Coordinates.ray (labels v))
        (Pushed.reading v)
