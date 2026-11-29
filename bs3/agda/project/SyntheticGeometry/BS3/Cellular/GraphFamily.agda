{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.GraphFamily where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F

module Family {ℓB ℓ : Level} {B : Type ℓB} (D : B → R.Diagram ℓ)
  (sets : (b : B) → isSet (R.Vertices (D b))) where
  morphism : {a b : B} → a ≡ b → F.Morphism (D a) (D b)
  F.vertices (morphism p) = subst (λ b → R.Vertices (D b)) p
  F.edges (morphism p) = subst (λ b → R.Edges (D b)) p
  F.left (morphism p) = substCommSlice (λ b → R.Edges (D b))
    (λ b → R.Vertices (D b)) (λ b → R.source (D b)) p
  F.right (morphism p) = substCommSlice (λ b → R.Edges (D b))
    (λ b → R.Vertices (D b)) (λ b → R.target (D b)) p

  vertex : {b : B} → R.Vertices (D b) → R.Realization (D b)
  vertex = G.vertex

  abstract
    transport-realize : {a b : B} (p : a ≡ b) (z : R.Realization (D a))
      → subst (λ b → R.Realization (D b)) p z ≡ F.realize (morphism p) z
    transport-realize {a = a} p = J (λ b p → (z : R.Realization (D a))
      → subst (λ b → R.Realization (D b)) p z ≡ F.realize (morphism p) z) base p
      where
      base : (z : R.Realization (D a))
        → subst (λ b → R.Realization (D b)) refl z ≡ F.realize (morphism refl) z
      base z = transportRefl z ∙ sym
        (F.relabel (sets a) (morphism refl) (F.identity (D a))
          transportRefl transportRefl z ∙ F.realize-identity (D a) z)

    transport-realize-vertex : {a b : B} (p : a ≡ b)
      {v : R.Vertices (D a)} {w : R.Vertices (D b)}
      (q : PathP (λ i → R.Vertices (D (p i))) v w)
      → transport-realize p (G.vertex v) ∙ cong G.vertex (fromPathP q)
        ≡ fromPathP (λ i → G.vertex {V = R.Vertices (D (p i))}
          {E = R.Edges (D (p i))} {l = R.source (D (p i))} {r = R.target (D (p i))} (q i))
    transport-realize-vertex {a} p {v} {w} q = J
      (λ b p → (w : R.Vertices (D b)) (q : PathP (λ i → R.Vertices (D (p i))) v w)
        → transport-realize p (G.vertex v) ∙ cong G.vertex (fromPathP q)
          ≡ fromPathP (λ i → G.vertex {V = R.Vertices (D (p i))}
            {E = R.Edges (D (p i))} {l = R.source (D (p i))} {r = R.target (D (p i))} (q i)))
      at-refl p w q
      where
      base : (z : R.Realization (D a))
        → subst (λ b → R.Realization (D b)) refl z ≡ F.realize (morphism {a = a} refl) z
      base z = transportRefl z ∙ sym
        (F.relabel (sets a) (morphism {a = a} refl) (F.identity (D a))
          transportRefl transportRefl z ∙ F.realize-identity (D a) z)
      computation : transport-realize {a = a} refl (G.vertex v) ≡ base (G.vertex v)
      computation = cong (λ h → h (G.vertex v))
        (JRefl (λ b p → (z : R.Realization (D a))
          → subst (λ b → R.Realization (D b)) p z ≡ F.realize (morphism p) z) base)
      at-constant : transport-realize {a = a} refl (G.vertex v) ∙ cong (vertex {b = a}) (transportRefl v)
        ≡ transportRefl (vertex {b = a} v)
      at-constant = cong (_∙ cong (vertex {b = a}) (transportRefl v)) computation
        ∙ cong (λ q → (transportRefl (vertex {b = a} v) ∙ sym q) ∙ cong (vertex {b = a}) (transportRefl v))
          (sym (rUnit (cong (vertex {b = a}) (transportRefl v))))
        ∙ sym (assoc (transportRefl (vertex {b = a} v)) (sym (cong (vertex {b = a}) (transportRefl v))) (cong (vertex {b = a}) (transportRefl v)))
        ∙ cong (transportRefl (vertex {b = a} v) ∙_) (lCancel (cong (vertex {b = a}) (transportRefl v)))
        ∙ sym (rUnit (transportRefl (vertex {b = a} v)))
      at-refl : (w : R.Vertices (D a)) (q : v ≡ w)
        → transport-realize {a = a} refl (G.vertex v) ∙ cong (vertex {b = a}) (fromPathP {A = λ _ → R.Vertices (D a)} q)
          ≡ fromPathP {A = λ _ → R.Realization (D a)} (cong (vertex {b = a}) q)
      at-refl w q = J (λ w q → transport-realize {a = a} refl (G.vertex v)
        ∙ cong (vertex {b = a}) (fromPathP {A = λ _ → R.Vertices (D a)} q)
          ≡ fromPathP {A = λ _ → R.Realization (D a)} (cong (vertex {b = a}) q)) at-constant q
