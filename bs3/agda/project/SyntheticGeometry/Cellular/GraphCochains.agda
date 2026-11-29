{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.GraphCochains where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (PathP≃Path)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.BoundaryCochains as BC

private
  variable
    ℓI ℓCell ℓQ ℓZ : Level

module Graph (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Graph (presentation t) → Type ℓQ) (Z : Pointed ℓZ) where
  module Cells (t : I) = F.Presentation (presentation t)
  Total = Σ[ t ∈ I ] Σ[ x ∈ F.Graph (presentation t) ] Q t x
  Vertices = Σ[ t ∈ I ] Σ[ v ∈ Cells.Vertex t ] Q t (F.point v)
  Edges = (t : I) (e : Cells.Edge t) → Q t (F.point (Cells.target t e)) → typ (Ω Z)
  Values : (t : I) → F.Graph (presentation t) → Type _
  Values t x = Q t x → typ Z
  Nodes = (t : I) (v : Cells.Vertex t) → Values t (F.point v)
  Forms : Nodes → Type _
  Forms n = (t : I) (e : Cells.Edge t) → PathP (λ i → Values t (F.edge e i))
    (n t (Cells.source t e)) (n t (Cells.target t e))
  zero-nodes : Nodes
  zero-nodes _ _ _ = pt Z

  form-equiv : (t : I) (e : Cells.Edge t)
    → PathP (λ i → Values t (F.edge e i)) (zero-nodes t (Cells.source t e))
        (zero-nodes t (Cells.target t e))
      ≃ (subst (Values t) (F.edge e) (zero-nodes t (Cells.source t e))
        ≡ zero-nodes t (Cells.target t e))
  form-equiv t e = PathP≃Path (λ i → Values t (F.edge e i)) _ _

  constant-transport : (t : I) (e : Cells.Edge t)
    → subst (Values t) (F.edge e) (zero-nodes t (Cells.source t e))
      ≡ zero-nodes t (Cells.target t e)
  constant-transport t e = fromPathP {A = λ i → Values t (F.edge e i)}
    {x = zero-nodes t (Cells.source t e)} {y = zero-nodes t (Cells.target t e)} (λ i _ → pt Z)

  terms : Edges → Forms zero-nodes
  terms w t e = invEq (form-equiv t e) (constant-transport t e ∙ funExt (w t e))

  build : (n : Nodes) → Forms n → Total → typ Z
  build n q (t , x , u) = section t x u
    where
    section : (t : I) (x : F.Graph (presentation t)) → Values t x
    section t (F.point v) = n t v
    section t (F.edge e i) = q t e i

  realize : Edges → Total → typ Z
  realize w = build zero-nodes (terms w)

  at-zero : (q : Forms zero-nodes) → Σ[ w ∈ Edges ] terms w ≡ q
  at-zero q = w , funExt λ t → funExt λ e →
    cong (invEq (form-equiv t e))
      (assoc (constant-transport t e) (sym (constant-transport t e)) (fst (form-equiv t e) (q t e))
        ∙ cong (_∙ fst (form-equiv t e) (q t e)) (rCancel (constant-transport t e))
        ∙ sym (lUnit _))
    ∙ retEq (form-equiv t e) (q t e)
    where
    w : Edges
    w t e = funExt⁻ (sym (constant-transport t e) ∙ fst (form-equiv t e) (q t e))

  normalized : (n : Nodes) (q : Forms n) → zero-nodes ≡ n
    → Σ[ w ∈ Edges ] realize w ≡ build n q
  normalized n q p = J (λ n p → (q : Forms n) → Σ[ w ∈ Edges ] realize w ≡ build n q)
    (λ q → fst (at-zero q) , cong (build zero-nodes) (snd (at-zero q))) p q

  complete : D.Dimension ℓZ 1 Vertices → isConnected 3 (typ Z) → (h : Total → typ Z)
    → PT.∥ (Σ[ w ∈ Edges ] realize w ≡ h) ∥₁
  complete dimension connected h = PT.map finish
    (BC.dimension-null 1 dimension Z connected (λ { (t , v , u) → h (t , F.point v , u) }))
    where
    n : Nodes
    n t v u = h (t , F.point v , u)
    q : Forms n
    q t e i u = h (t , F.edge e i , u)
    eta : build n q ≡ h
    eta = funExt λ { (t , x , u) → homotopy t x u }
      where
      homotopy : (t : I) (x : F.Graph (presentation t)) (u : Q t x)
        → build n q (t , x , u) ≡ h (t , x , u)
      homotopy t (F.point v) _ = refl
      homotopy t (F.edge e i) _ = refl
    finish : ((λ _ → pt Z) ≡ (λ { (t , v , u) → h (t , F.point v , u) }))
      → Σ[ w ∈ Edges ] realize w ≡ h
    finish p = fst z , snd z ∙ eta
      where
      z = normalized n q (λ i t v u → p i (t , v , u))
