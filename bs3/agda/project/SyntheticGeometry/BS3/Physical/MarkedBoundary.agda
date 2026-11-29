{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.MarkedBoundary where

-- A marked triangle projects onto the full six-part original attaching
-- circle, including the transported endpoint witnesses.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
import Cubical.HITs.S1 as C
import SyntheticGeometry.Cellular.CapGluing as G

private
  variable ℓ : Level

module Graph {V E : Type ℓ} (l r : E → V) (M : V → Type ℓ)
  (ok : (e : E) → M (l e) → M (r e) → Type ℓ) where
  Nodes = Σ V M
  Edges = Σ[ e ∈ E ] Σ[ x ∈ M (l e) ] Σ[ y ∈ M (r e) ] ok e x y
  source target : Edges → Nodes
  source (e , x , y , yes) = l e , x
  target (e , x , y , yes) = r e , y
  Marked = G.Graph Nodes Edges source target
  Plain = G.Graph V E l r
  forget : Marked → Plain
  forget (G.vertex (v , x)) = G.vertex v
  forget (G.edge (e , x , y , yes) i) = G.edge e i
  module Raw = G.GraphWords l r using (word; circle)
  module Words = G.GraphWords source target using (word; circle)

  over : {v w : V} (p : v ≡ w) (x : M v) → Path Nodes (v , x) (w , subst M p x)
  over p x = ΣPathP (p , toPathP refl)

  module Face (e₀ e₁ e₂ : E) (p₀₁ : l e₀ ≡ l e₂)
    (p₁₂ : r e₀ ≡ l e₁) (p₂₃ : r e₁ ≡ r e₂)
    (x : M (l e₀)) (y : M (r e₀)) (z : M (r e₁))
    (first : ok e₀ x y) (last : ok e₁ (subst M p₁₂ y) z)
    (long : ok e₂ (subst M p₀₁ x) (subst M p₂₃ z)) where
    left right outer : Edges
    left = e₀ , x , y , first
    right = e₁ , subst M p₁₂ y , z , last
    outer = e₂ , subst M p₀₁ x , subst M p₂₃ z , long
    marked-word = Words.word left right outer (over p₀₁ x) (over p₁₂ y) (over p₂₃ z)
    raw-word = Raw.word e₀ e₁ e₂ p₀₁ p₁₂ p₂₃

    word-agreement : cong forget marked-word ≡ raw-word
    word-agreement = G.cong-six forget (G.edge left) (cong G.vertex (over p₁₂ y))
      (G.edge right) (cong G.vertex (over p₂₃ z)) (sym (G.edge outer))
      (sym (cong G.vertex (over p₀₁ x)))

    boundary : C.S¹ → Marked
    boundary = Words.circle left right outer (over p₀₁ x) (over p₁₂ y) (over p₂₃ z)
    raw : C.S¹ → Plain
    raw = Raw.circle e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
    boundary-agreement : (t : C.S¹) → forget (boundary t) ≡ raw t
    boundary-agreement C.base = refl
    boundary-agreement (C.loop i) j = word-agreement j i
