{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyQuad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingData as D

record Edges {ℓ} (A : Type ℓ) : Type ℓ where
  constructor edges
  field
    top bottom outgoing incoming : A

module At {ℓ : Level} {A : Type ℓ} {n s : A} where
  pack : T.Frame n s → Edges (n ≡ s)
  pack x = edges (x T.top) (x T.bottom) (x T.outgoing) (x T.incoming)

  Fill : Edges (n ≡ s) → Type ℓ
  Fill x = R.Oriented (Edges.top x) (Edges.bottom x) (Edges.outgoing x) (Edges.incoming x)
  module Source = D.Family (T.Fill {n = n} {s = s})
  module Quad = D.Family Fill

  total : Source.Total → Quad.Total
  total x = pack (fst x) , snd x

  project : {a b : Source.Total} → Source.Data a b → Quad.Data (total a) (total b)
  project h .fst = cong pack (fst h)
  project h .snd = snd h

module Paste {ℓ : Level} {A : Type ℓ} {x y : Edges A}
  {p q r : x ≡ y} (a : p ≡ q) (h : q ≡ r) (b : p ≡ r) where
  Component : (Edges A → A) → Type ℓ
  Component f = cong (cong f) a ∙ cong (cong f) h ≡ cong (cong f) b

  assemble : Component Edges.top → Component Edges.bottom
    → Component Edges.outgoing → Component Edges.incoming → a ∙ h ≡ b
  assemble t d o v l i j =
    edges (whole Edges.top t l i j) (whole Edges.bottom d l i j)
      (whole Edges.outgoing o l i j) (whole Edges.incoming v l i j)
    where
    whole : (f : Edges A → A) → Component f → cong (cong f) (a ∙ h) ≡ cong (cong f) b
    whole f part = congFunct (cong f) a h ∙ part

  AtEdge : T.Edge → Type ℓ
  AtEdge T.top = Component Edges.top
  AtEdge T.bottom = Component Edges.bottom
  AtEdge T.outgoing = Component Edges.outgoing
  AtEdge T.incoming = Component Edges.incoming

  assemble-edges : ((e : T.Edge) → AtEdge e) → a ∙ h ≡ b
  assemble-edges f = assemble (f T.top) (f T.bottom) (f T.outgoing) (f T.incoming)

-- A frame is a function on the edges. Evaluation of a pasted face first
-- distributes over path composition; the edge-wise equality then applies.
module Pointwise {ℓE ℓA : Level} {E : Type ℓE} {A : Type ℓA} {x y : E → A}
  {p q r : x ≡ y} (a : p ≡ q) (h : q ≡ r) (b : p ≡ r) where

  AtEdge : E → Type ℓA
  AtEdge e = cong (cong (λ frame → frame e)) a ∙ cong (cong (λ frame → frame e)) h
    ≡ cong (cong (λ frame → frame e)) b

  assemble-edges : ((e : E) → AtEdge e) → a ∙ h ≡ b
  assemble-edges parts t i j e = (congFunct (cong (λ frame → frame e)) a h ∙ parts e) t i j

-- Specify a path of edge-indexed functions with its literal boundaries.
edge-path : ∀ {ℓ} {A : Type ℓ} {f g : T.Edge → A}
  → f T.top ≡ g T.top → f T.bottom ≡ g T.bottom
  → f T.outgoing ≡ g T.outgoing → f T.incoming ≡ g T.incoming → f ≡ g
edge-path t b o v i T.top = t i
edge-path t b o v i T.bottom = b i
edge-path t b o v i T.outgoing = o i
edge-path t b o v i T.incoming = v i
