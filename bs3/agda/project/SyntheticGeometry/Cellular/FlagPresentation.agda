{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.FlagPresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
import Cubical.HITs.S1.Base as Circle
import Cubical.HITs.Pushout.Base as Pushout

-- The finite incidence labels may be sets while their geometric
-- realization remains completely untruncated.
record Presentation (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    Vertex Edge Triangle : Type ℓ
    source target : Edge → Vertex
    first last long : Triangle → Edge
    endpoint₀₁ : (t : Triangle) → source (first t) ≡ source (long t)
    endpoint₁₂ : (t : Triangle) → target (first t) ≡ source (last t)
    endpoint₂₃ : (t : Triangle) → target (last t) ≡ target (long t)
open Presentation

record Relabelling {ℓ : Level} (P Q : Presentation ℓ) : Type ℓ where
  field
    vertices : Vertex P ≃ Vertex Q
    edges : Edge P ≃ Edge Q
    triangles : Triangle P ≃ Triangle Q
    source-natural : (e : Edge P)
      → fst vertices (source P e) ≡ source Q (fst edges e)
    target-natural : (e : Edge P)
      → fst vertices (target P e) ≡ target Q (fst edges e)
    first-natural : (t : Triangle P)
      → fst edges (first P t) ≡ first Q (fst triangles t)
    last-natural : (t : Triangle P)
      → fst edges (last P t) ≡ last Q (fst triangles t)
    long-natural : (t : Triangle P)
      → fst edges (long P t) ≡ long Q (fst triangles t)

module _ {ℓ : Level} {P Q : Presentation ℓ} (r : Relabelling P Q)
  (set-vertices : isSet (Vertex P)) where
  open Relabelling r

  private
    V = ua vertices
    E = ua edges
    T = ua triangles

    s : PathP (λ i → E i → V i) (source P) (source Q)
    s = ua→ (λ e → ua-gluePath vertices (source-natural e))
    t : PathP (λ i → E i → V i) (target P) (target Q)
    t = ua→ (λ e → ua-gluePath vertices (target-natural e))
    a : PathP (λ i → T i → E i) (first P) (first Q)
    a = ua→ (λ f → ua-gluePath edges (first-natural f))
    b : PathP (λ i → T i → E i) (last P) (last Q)
    b = ua→ (λ f → ua-gluePath edges (last-natural f))
    c : PathP (λ i → T i → E i) (long P) (long Q)
    c = ua→ (λ f → ua-gluePath edges (long-natural f))

    set-along : (i : I) → isSet (V i)
    set-along i = transport (λ j → isSet (V (i ∧ j))) set-vertices

  -- Only the endpoint witnesses between incidence labels are compared
  -- by setness.  No equality of paths in the geometric realization is
  -- inferred from this argument.
  presentation-path : P ≡ Q
  Vertex (presentation-path i) = V i
  Edge (presentation-path i) = E i
  Triangle (presentation-path i) = T i
  source (presentation-path i) = s i
  target (presentation-path i) = t i
  first (presentation-path i) = a i
  last (presentation-path i) = b i
  long (presentation-path i) = c i
  endpoint₀₁ (presentation-path i) =
    isProp→PathP (λ j → isPropΠ λ (f : T j) → set-along j (s j (a j f)) (s j (c j f)))
      (endpoint₀₁ P) (endpoint₀₁ Q) i
  endpoint₁₂ (presentation-path i) =
    isProp→PathP (λ j → isPropΠ λ (f : T j) → set-along j (t j (a j f)) (s j (b j f)))
      (endpoint₁₂ P) (endpoint₁₂ Q) i
  endpoint₂₃ (presentation-path i) =
    isProp→PathP (λ j → isPropΠ λ (f : T j) → set-along j (t j (b j f)) (t j (c j f)))
      (endpoint₂₃ P) (endpoint₂₃ Q) i

-- Native, untruncated graph and cell attachment.  This is the actual
-- cone-on-circle realization of the retained Rocq FlagCells source.
data Graph {ℓ : Level} (P : Presentation ℓ) : Type ℓ where
  point : Vertex P → Graph P
  edge : (e : Edge P) → point (source P e) ≡ point (target P e)

boundary-word : {ℓ : Level} (P : Presentation ℓ) (f : Triangle P)
  → Path (Graph P) (point (source P (first P f)))
      (point (source P (first P f)))
boundary-word P f = edge (first P f)
  ∙ cong point (endpoint₁₂ P f)
  ∙ edge (last P f)
  ∙ cong point (endpoint₂₃ P f)
  ∙ sym (edge (long P f))
  ∙ sym (cong point (endpoint₀₁ P f))

boundary-map : {ℓ : Level} (P : Presentation ℓ)
  → Triangle P × Circle.S¹ → Graph P
boundary-map P (f , Circle.base) = point (source P (first P f))
boundary-map P (f , Circle.loop i) = boundary-word P f i

Realization : {ℓ : Level} → Presentation ℓ → Type ℓ
Realization P = Pushout.Pushout (boundary-map P) fst

relabel-realization : {ℓ : Level} {P Q : Presentation ℓ}
  → Relabelling P Q → isSet (Vertex P) → Realization P ≃ Realization Q
relabel-realization r h = pathToEquiv (cong Realization (presentation-path r h))

relabel-triangle-beta : {ℓ : Level} {P Q : Presentation ℓ}
  (r : Relabelling P Q) (h : isSet (Vertex P)) (t : Triangle P)
  → transport (cong Triangle (presentation-path r h)) t
    ≡ fst (Relabelling.triangles r) t
relabel-triangle-beta r h t = uaβ (Relabelling.triangles r) t

realization-vertex : {ℓ : Level} {P : Presentation ℓ} → Vertex P → Realization P
realization-vertex v = Pushout.inl (point v)

realization-apex : {ℓ : Level} {P : Presentation ℓ} → Triangle P → Realization P
realization-apex = Pushout.inr

relabel-vertex-beta : {ℓ : Level} {P Q : Presentation ℓ}
  (r : Relabelling P Q) (h : isSet (Vertex P)) (v : Vertex P)
  → fst (relabel-realization r h) (realization-vertex v)
    ≡ realization-vertex (fst (Relabelling.vertices r) v)
relabel-vertex-beta r h v = fromPathP λ i →
  realization-vertex {P = presentation-path r h i}
    (ua-gluePt (Relabelling.vertices r) i v)

relabel-apex-beta : {ℓ : Level} {P Q : Presentation ℓ}
  (r : Relabelling P Q) (h : isSet (Vertex P)) (t : Triangle P)
  → fst (relabel-realization r h) (realization-apex t)
    ≡ realization-apex (fst (Relabelling.triangles r) t)
relabel-apex-beta r h t = fromPathP λ i →
  realization-apex {P = presentation-path r h i}
    (ua-gluePt (Relabelling.triangles r) i t)
