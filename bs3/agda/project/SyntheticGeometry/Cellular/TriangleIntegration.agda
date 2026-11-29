{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.TriangleIntegration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport using (substSubst⁻)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.S1 as C
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.GraphIntegration as GI

private
  variable
    ℓI ℓCell ℓQ ℓZ : Level

module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ) (Z : Pointed ℓZ) where
  module Cells (t : I) = F.Presentation (presentation t)
  GraphFiber : (t : I) → F.Graph (presentation t) → Type ℓQ
  GraphFiber t x = Q t (P.inl x)
  module Graph = GI.Graph I presentation GraphFiber Z

  module Triangle (k : Graph.Edges) (t : I) (d : Cells.Triangle t) where
    module Read = Graph.Reading k t
    open Read using (step; step-product; step-inverse; step-node; step-edge)
    first = Cells.first t d
    middle = Cells.last t d
    long = Cells.long t d
    first-path = F.edge {P = presentation t} first
    middle-path = F.edge {P = presentation t} middle
    long-path = F.edge {P = presentation t} long
    join₁ = cong (F.point {P = presentation t}) (Cells.endpoint₁₂ t d)
    join₂ = cong (F.point {P = presentation t}) (Cells.endpoint₂₃ t d)
    join₀ = cong (F.point {P = presentation t}) (Cells.endpoint₀₁ t d)
    Start = GraphFiber t (F.point (Cells.source t first))

    first-sample : Start → GraphFiber t (F.point (Cells.target t first))
    first-sample = subst (GraphFiber t) first-path
    middle-sample : Start → GraphFiber t (F.point (Cells.target t middle))
    middle-sample u = subst (GraphFiber t) middle-path
      (subst (GraphFiber t) join₁ (first-sample u))
    long-sample : Start → GraphFiber t (F.point (Cells.target t long))
    long-sample u = subst (GraphFiber t) join₂ (middle-sample u)

    word : (u : Start) → step (F.boundary-word (presentation t) d) u
      ≡ (k t first (first-sample u) ∙ k t middle (middle-sample u))
        ∙ sym (k t long (long-sample u))
    word u = step-product first-path (join₁ ∙ middle-path ∙ join₂ ∙ sym long-path ∙ sym join₀) u
      ∙ cong₂ _∙_ (step-edge first u) (after-first (first-sample u))
      ∙ assoc (k t first (first-sample u)) (k t middle (middle-sample u))
          (sym (k t long (long-sample u)))
      where
      after-long : (v : GraphFiber t (F.point (Cells.target t long)))
        → step (sym long-path ∙ sym join₀) v ≡ sym (k t long v)
      after-long v = step-product (sym long-path) (sym join₀) v
        ∙ cong₂ _∙_
          (step-inverse long-path v
            ∙ cong sym (step-edge long (subst (GraphFiber t) (sym long-path) v)
              ∙ cong (k t long) (substSubst⁻ (GraphFiber t) long-path v)))
          (step-node (sym (Cells.endpoint₀₁ t d)) (subst (GraphFiber t) (sym long-path) v))
        ∙ sym (rUnit _)
      after-middle : (v : GraphFiber t (F.point (Cells.target t middle)))
        → step (join₂ ∙ sym long-path ∙ sym join₀) v
          ≡ sym (k t long (subst (GraphFiber t) join₂ v))
      after-middle v = step-product join₂ (sym long-path ∙ sym join₀) v
        ∙ cong₂ _∙_ (step-node (Cells.endpoint₂₃ t d) v)
          (after-long (subst (GraphFiber t) join₂ v)) ∙ sym (lUnit _)
      middle-and-after : (v : GraphFiber t (F.point (Cells.source t middle)))
        → step (middle-path ∙ join₂ ∙ sym long-path ∙ sym join₀) v
          ≡ k t middle (subst (GraphFiber t) middle-path v)
            ∙ sym (k t long (subst (GraphFiber t) join₂ (subst (GraphFiber t) middle-path v)))
      middle-and-after v = step-product middle-path (join₂ ∙ sym long-path ∙ sym join₀) v
        ∙ cong₂ _∙_ (step-edge middle v) (after-middle (subst (GraphFiber t) middle-path v))
      after-first : (v : GraphFiber t (F.point (Cells.target t first)))
        → step (join₁ ∙ middle-path ∙ join₂ ∙ sym long-path ∙ sym join₀) v
          ≡ k t middle (subst (GraphFiber t) middle-path (subst (GraphFiber t) join₁ v))
            ∙ sym (k t long (subst (GraphFiber t) join₂
              (subst (GraphFiber t) middle-path (subst (GraphFiber t) join₁ v))))
      after-first v = step-product join₁ (middle-path ∙ join₂ ∙ sym long-path ∙ sym join₀) v
        ∙ cong₂ _∙_ (step-node (Cells.endpoint₁₂ t d) v)
          (middle-and-after (subst (GraphFiber t) join₁ v)) ∙ sym (lUnit _)

    start : Q t (F.realization-apex d) → Start
    start v = subst (Q t) (sym (P.push (d , C.base))) v
    evaluate : Q t (F.realization-apex d) → C.S¹ → typ Z
    evaluate v theta = Graph.section k t (F.boundary-map (presentation t) (d , theta))
      (subst (Q t) (sym (P.push (d , theta))) v)
    generator : (v : Q t (F.realization-apex d))
      → cong (evaluate v) C.loop
        ≡ (k t first (first-sample (start v)) ∙ k t middle (middle-sample (start v)))
          ∙ sym (k t long (long-sample (start v)))
    generator v = Read.trace (λ i → F.boundary-word (presentation t) d i ,
      subst (Q t) (sym (P.push (d , C.loop i))) v) ∙ word (start v)
