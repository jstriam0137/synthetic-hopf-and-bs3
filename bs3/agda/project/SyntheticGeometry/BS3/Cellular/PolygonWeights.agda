{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.PolygonWeights where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Cellular.DirectedChart as D
import SyntheticGeometry.BS3.Cellular.PolygonAdvance as A

collapse : {ℓ : Level} {D : R.Diagram ℓ} → (R.Edges D → base ≡ base) → R.Realization D → S¹
collapse w (G.vertex x) = base
collapse w (G.edge d i) = w d i

remove-units : {ℓ : Level} {X : Type ℓ} {x y : X} (p : x ≡ y) → (refl ∙∙ p ∙∙ refl) ≡ p
remove-units p j i = doubleCompPath-filler refl p refl (~ j) i

image-edge : {ℓ ℓ' : Level} {D : R.Diagram ℓ} {E : R.Diagram ℓ'}
  (f : F.Morphism D E) (w : R.Edges E → base ≡ base) (d : R.Edges D)
  → cong (λ x → collapse {D = E} w (F.realize f x)) (G.edge d) ≡ w (F.edges f d)
image-edge {D = D} {E = E} f w d = cong-∙∙ (collapse {D = E} w) (cong G.vertex (F.left f d))
  (G.edge (F.edges f d)) (sym (cong G.vertex (F.right f d))) ∙ remove-units (w (F.edges f d))

module Directed {ℓ : Level} (V E X : Type ℓ) (v : X → V) (e : X → E)
  (out : (V ⊎ E) ≃ X) (cv : (x : V) → v (fst out (inl x)) ≡ x)
  (ce : (y : E) → e (fst out (inr y)) ≡ y) where
  module C = D.Chart V E X v e out cv ce
  read : (X → base ≡ base) → R.Realization C.incidence-diagram → S¹
  read = collapse {D = C.incidence-diagram}
  weight : (X → base ≡ base) → (V ⊎ E) → base ≡ base
  weight w (inl x) = w (fst out (inl x))
  weight w (inr y) = sym (w (fst out (inr y)))
  image : (w : X → base ≡ base) (x : V ⊎ E)
    → cong (λ z → read w (fst C.directed-chart z)) (G.edge x) ≡ weight w x
  image w x = endpoint ∙ label x
    where
    middle : R.Realization C.reversed-diagram → S¹
    middle z = read w (F.realize C.Labels.morphism (C.reverse-forward z))
    endpoint : cong (λ z → read w (fst C.directed-chart z)) (G.edge x)
      ≡ cong middle (G.edge x)
    endpoint = cong-∙∙ middle (cong G.vertex (F.left C.Endpoints.morphism x))
      (G.edge x) (sym (cong G.vertex (F.right C.Endpoints.morphism x)))
      ∙ remove-units (cong middle (G.edge x))
    label : (x : V ⊎ E) → cong middle (G.edge x) ≡ weight w x
    label (inl v) = image-edge C.Labels.morphism w (inl v)
    label (inr e) = cong sym (image-edge C.Labels.morphism w (inr e))

  module Walk (setN : isSet (V ⊎ E)) where
    module Advance = A.Advance (V ⊎ E) setN C.next
    vertex-walk : (n : ℕ) (x : V ⊎ E)
      → Path Advance.Polygon (G.vertex x) (G.vertex (Advance.iterate n x))
    vertex-walk zero x = refl
    vertex-walk (suc n) x = G.edge x ∙ vertex-walk n (C.next x)
    walk-computes : (n : ℕ) (x : V ⊎ E)
      → Advance.walk n (G.vertex x) ∙ Advance.vertex-path n x ≡ vertex-walk n x
    walk-computes zero x = sym (rUnit refl)
    walk-computes (suc n) x = sym (assoc (G.edge x)
      (Advance.walk n (G.vertex (C.next x))) (Advance.vertex-path n (C.next x)))
      ∙ cong (G.edge x ∙_) (walk-computes n (C.next x))
    abstract
      sum : (w : X → base ≡ base) → ℕ → (V ⊎ E) → base ≡ base
      sum w zero x = refl
      sum w (suc n) x = weight w x ∙ sum w n (C.next x)
      sum-zero : (w : X → base ≡ base) (x : V ⊎ E) → sum w zero x ≡ refl
      sum-zero w x = refl
      sum-step : (w : X → base ≡ base) (n : ℕ) (x : V ⊎ E)
        → sum w (suc n) x ≡ weight w x ∙ sum w n (C.next x)
      sum-step w n x = refl
    walk-weight : (w : X → base ≡ base) (n : ℕ) (x : V ⊎ E)
      → cong (λ z → read w (fst C.directed-chart z)) (vertex-walk n x) ≡ sum w n x
    walk-weight w zero x = sym (sum-zero w x)
    walk-weight w (suc n) x = cong-∙ (λ z → read w (fst C.directed-chart z))
      (G.edge x) (vertex-walk n (C.next x))
      ∙ cong₂ _∙_ (image w x) (walk-weight w n (C.next x)) ∙ sym (sum-step w n x)
    abstract
      corrected-half : (n : ℕ) (x y : V ⊎ E) → Advance.iterate n x ≡ y
        → Path (R.Realization C.incidence-diagram) (G.vertex x) (G.vertex y)
      corrected-half n x y p = cong (fst C.directed-chart) (vertex-walk n x) ∙ cong G.vertex p
      corrected-half-readback : (n : ℕ) (x y : V ⊎ E) (p : Advance.iterate n x ≡ y)
        → corrected-half n x y p ≡ cong (fst C.directed-chart) (vertex-walk n x) ∙ cong G.vertex p
      corrected-half-readback n x y p = refl
      corrected-weight : (w : X → base ≡ base) (n : ℕ) (x y : V ⊎ E)
        (p : Advance.iterate n x ≡ y) → cong (read w) (corrected-half n x y p) ≡ sum w n x
      corrected-weight w n x y p = cong-∙ (read w)
        (cong (fst C.directed-chart) (vertex-walk n x)) (cong G.vertex p)
        ∙ cong (_∙ refl) (walk-weight w n x) ∙ sym (rUnit (sum w n x))
