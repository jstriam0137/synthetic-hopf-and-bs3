{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.GraphFunctor where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G
open import SyntheticGeometry.BS3.Cellular.GraphRelabelling using (Diagram; Vertices; Edges; source; target; Realization)

record Morphism {ℓ ℓ' : Level} (D : Diagram ℓ) (E : Diagram ℓ') : Type (ℓ-max ℓ ℓ') where
  field
    vertices : Vertices D → Vertices E
    edges : Edges D → Edges E
    left : (d : Edges D) → vertices (source D d) ≡ source E (edges d)
    right : (d : Edges D) → vertices (target D d) ≡ target E (edges d)
open Morphism public

realize : {ℓ ℓ' : Level} {D : Diagram ℓ} {E : Diagram ℓ'} → Morphism D E → Realization D → Realization E
realize f (G.vertex v) = G.vertex (vertices f v)
realize f (G.edge d i) = (cong G.vertex (left f d) ∙∙ G.edge (edges f d) ∙∙ sym (cong G.vertex (right f d))) i

identity : {ℓ : Level} (D : Diagram ℓ) → Morphism D D
vertices (identity D) v = v
edges (identity D) d = d
left (identity D) d = refl
right (identity D) d = refl

realize-identity : {ℓ : Level} (D : Diagram ℓ) (x : Realization D) → realize (identity D) x ≡ x
realize-identity D (G.vertex v) = refl
realize-identity D (G.edge d i) j = doubleCompPath-filler refl (G.edge d) refl (~ j) i

morphism-path : {ℓ ℓ' : Level} {D : Diagram ℓ} {E : Diagram ℓ'} → isSet (Vertices E)
  → (f g : Morphism D E) → ((v : Vertices D) → vertices f v ≡ vertices g v)
  → ((d : Edges D) → edges f d ≡ edges g d) → f ≡ g
vertices (morphism-path setE f g pv pe i) v = pv v i
edges (morphism-path setE f g pv pe i) d = pe d i
left (morphism-path {D = D} {E = E} setE f g pv pe i) d = isProp→PathP
  (λ i → setE (pv (source D d) i) (source E (pe d i))) (left f d) (left g d) i
right (morphism-path {D = D} {E = E} setE f g pv pe i) d = isProp→PathP
  (λ i → setE (pv (target D d) i) (target E (pe d i))) (right f d) (right g d) i

relabel : {ℓ ℓ' : Level} {D : Diagram ℓ} {E : Diagram ℓ'} → isSet (Vertices E)
  → (f g : Morphism D E) → ((v : Vertices D) → vertices f v ≡ vertices g v)
  → ((d : Edges D) → edges f d ≡ edges g d)
  → (x : Realization D) → realize f x ≡ realize g x
relabel setE f g pv pe x i = realize (morphism-path setE f g pv pe i) x
relabel-vertex : {ℓ ℓ' : Level} {D : Diagram ℓ} {E : Diagram ℓ'} (setE : isSet (Vertices E))
  (f g : Morphism D E) (pv : (v : Vertices D) → vertices f v ≡ vertices g v)
  (pe : (d : Edges D) → edges f d ≡ edges g d) (v : Vertices D)
  → relabel setE f g pv pe (G.vertex v) ≡ cong G.vertex (pv v)
relabel-vertex setE f g pv pe v = refl

compose : {ℓ ℓ' ℓ'' : Level} {D : Diagram ℓ} {E : Diagram ℓ'} {F : Diagram ℓ''}
  → Morphism D E → Morphism E F → Morphism D F
vertices (compose f g) = vertices g ∘ vertices f
edges (compose f g) = edges g ∘ edges f
left (compose f g) d = cong (vertices g) (left f d) ∙ left g (edges f d)
right (compose f g) d = cong (vertices g) (right f d) ∙ right g (edges f d)

private
  splice-five : {ℓ : Level} {A : Type ℓ} {a b c d e f : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f)
    → ((p ∙ q) ∙∙ r ∙∙ (s ∙ t)) ≡ (p ∙∙ (q ∙∙ r ∙∙ s) ∙∙ t)
  splice-five p q r s t = doubleCompPath-elim (p ∙ q) r (s ∙ t)
    ∙ assoc ((p ∙ q) ∙ r) s t
    ∙ cong (λ u → (u ∙ s) ∙ t) (sym (assoc p q r))
    ∙ cong (_∙ t) (sym (assoc p (q ∙ r) s))
    ∙ cong (λ u → (p ∙ u) ∙ t) (sym (doubleCompPath-elim q r s))
    ∙ sym (doubleCompPath-elim p (q ∙∙ r ∙∙ s) t)

module _ {ℓ ℓ' ℓ'' : Level} {D : Diagram ℓ} {E : Diagram ℓ'} {F : Diagram ℓ''}
  (f : Morphism D E) (g : Morphism E F) where
  private
    point : Vertices F → Realization F
    point = G.vertex
    edge-compose : (d : Edges D)
      → cong (realize (compose f g)) (G.edge d) ≡ cong (realize g ∘ realize f) (G.edge d)
    edge-compose d =
      cong₂ join-at
        (cong-∙ point (cong (vertices g) (left f d)) (left g (edges f d)))
        (cong-∙ point (cong (vertices g) (right f d)) (right g (edges f d)))
      ∙ cong (λ u → (p ∙ q) ∙∙ r ∙∙ u) (symDistr s t)
      ∙ splice-five p q r (sym t) (sym s)
      ∙ sym (cong-∙∙ (realize g) (cong G.vertex (left f d))
        (G.edge (edges f d)) (sym (cong G.vertex (right f d))))
      where
      join-at : (point (vertices g (vertices f (source D d))) ≡ point (source F (edges g (edges f d))))
        → (point (vertices g (vertices f (target D d))) ≡ point (target F (edges g (edges f d))))
        → point (vertices g (vertices f (source D d))) ≡ point (vertices g (vertices f (target D d)))
      join-at u v = u ∙∙ G.edge (edges g (edges f d)) ∙∙ sym v
      p : point (vertices g (vertices f (source D d))) ≡ point (vertices g (source E (edges f d)))
      p = cong point (cong (vertices g) (left f d))
      q : point (vertices g (source E (edges f d))) ≡ point (source F (edges g (edges f d)))
      q = cong point (left g (edges f d))
      r : point (source F (edges g (edges f d))) ≡ point (target F (edges g (edges f d)))
      r = G.edge (edges g (edges f d))
      s : point (vertices g (vertices f (target D d))) ≡ point (vertices g (target E (edges f d)))
      s = cong point (cong (vertices g) (right f d))
      t : point (vertices g (target E (edges f d))) ≡ point (target F (edges g (edges f d)))
      t = cong point (right g (edges f d))

  realize-compose : (x : Realization D) → realize (compose f g) x ≡ realize g (realize f x)
  realize-compose (G.vertex v) = refl
  realize-compose (G.edge d i) j = edge-compose d j i
