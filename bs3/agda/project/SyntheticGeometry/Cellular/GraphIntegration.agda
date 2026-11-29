{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.GraphIntegration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
import SyntheticGeometry.Cellular.FlagPresentation as F

private
  variable
    ℓA ℓQ ℓZ ℓI ℓCell : Level

-- Contractibility of the space of lifts, with endpoint allowed to vary,
-- gives all transport rules without an equality of geometric fillers.
module Paths {A : Type ℓA} (Q : A → Type ℓQ) {Z : Type ℓZ}
  (h : (x : A) → Q x → Z) (z : Z) where
  total : Σ A Q → Z
  total (x , u) = h x u
  Anchor : A → Type _
  Anchor x = (u : Q x) → h x u ≡ z
  lift-path : {x y : A} (p : x ≡ y) (u : Q x)
    → (x , u) ≡ (y , subst Q p u)
  lift-path p u i = p i , transport-filler (cong Q p) u i
  derivative : {x y : A} → Anchor x → Anchor y → (p : x ≡ y) → Q x → z ≡ z
  derivative a b p u = (sym (a u) ∙ cong total (lift-path p u)) ∙ b (subst Q p u)

  trace : {x y : A} (a : Anchor x) (b : Anchor y)
    {u : Q x} {v : Q y} (p : (x , u) ≡ (y , v))
    → derivative a b (cong fst p) u ≡ (sym (a u) ∙ cong total p) ∙ b v
  trace a b {u = u} {v = v} p = cong read
    (snd (isContrSinglP (λ i → Q (fst (p i))) u) (v , λ i → snd (p i)))
    where
    read : singlP (λ i → Q (fst (p i))) u → z ≡ z
    read (v , q) = (sym (a u) ∙ (λ i → h (fst (p i)) (q i))) ∙ b v

  product : {x y w : A} (a : Anchor x) (b : Anchor y) (c : Anchor w)
    (p : x ≡ y) (q : y ≡ w) (u : Q x)
    → derivative a c (p ∙ q) u
      ≡ derivative a b p u ∙ derivative b c q (subst Q p u)
  product a b c p q u =
    cong (λ r → derivative a c r u) (sym (cong-∙ fst pp qq))
    ∙ trace a c (pp ∙ qq)
    ∙ cong (λ r → (sym (a u) ∙ r) ∙ c _) (cong-∙ total pp qq)
    ∙ sym (algebra (sym (a u)) (cong total pp) (b _) (cong total qq) (c _))
    where
    pp = lift-path p u
    qq = lift-path q (subst Q p u)
    algebra : {a b c d e : Z} (r : a ≡ b) (s : b ≡ c) (k : c ≡ d)
      {w : Z} (t : c ≡ w) (v : w ≡ e)
      → ((r ∙ s) ∙ k) ∙ ((sym k ∙ t) ∙ v) ≡ (r ∙ (s ∙ t)) ∙ v
    algebra r s k t v =
      cong (((r ∙ s) ∙ k) ∙_) (sym (assoc (sym k) t v))
      ∙ sym (assoc (r ∙ s) k (sym k ∙ (t ∙ v)))
      ∙ cong ((r ∙ s) ∙_) (assoc k (sym k) (t ∙ v)
        ∙ cong (_∙ (t ∙ v)) (rCancel k) ∙ sym (lUnit (t ∙ v)))
      ∙ assoc (r ∙ s) t v ∙ cong (_∙ v) (sym (assoc r s t))

  inverse : {x y : A} (a : Anchor x) (b : Anchor y) (p : x ≡ y) (v : Q y)
    → derivative b a (sym p) v ≡ sym (derivative a b p (subst Q (sym p) v))
  inverse a b p v = sym (cong sym (trace a b (sym pp))
    ∙ symDistr (sym (a _) ∙ sym (cong total pp)) (b v)
    ∙ cong (sym (b v) ∙_) (symDistr (sym (a _)) (sym (cong total pp)))
    ∙ assoc (sym (b v)) (cong total pp) (a _))
    where
    pp = lift-path (sym p) v

module Graph (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Graph (presentation t) → Type ℓQ) (Z : Pointed ℓZ) where
  module Cells (t : I) = F.Presentation (presentation t)
  Edges = (t : I) (e : Cells.Edge t) → Q t (F.point (Cells.target t e)) → typ (Ω Z)
  Total = Σ[ t ∈ I ] Σ[ x ∈ F.Graph (presentation t) ] Q t x

  section : Edges → (t : I) (x : F.Graph (presentation t)) → Q t x → typ Z
  section k t (F.point v) u = pt Z
  section k t (F.edge e i) u = k t e (transp (λ j → Q t (F.edge e (i ∨ j))) i u) i
  realize : Edges → Total → typ Z
  realize k (t , x , u) = section k t x u

  module Reading (k : Edges) (t : I) where
    module Path = Paths (Q t) (section k t) (pt Z)
    step : {v w : Cells.Vertex t} (p : F.point v ≡ F.point w)
      → Q t (F.point v) → typ (Ω Z)
    step = Path.derivative (λ _ → refl) (λ _ → refl)

    step-product : {x y z : Cells.Vertex t} (p : F.point x ≡ F.point y)
      (q : F.point y ≡ F.point z) (u : Q t (F.point x))
      → step (p ∙ q) u ≡ step p u ∙ step q (subst (Q t) p u)
    step-product = Path.product (λ _ → refl) (λ _ → refl) (λ _ → refl)
    step-inverse : {x y : Cells.Vertex t} (p : F.point x ≡ F.point y) (v : Q t (F.point y))
      → step (sym p) v ≡ sym (step p (subst (Q t) (sym p) v))
    step-inverse = Path.inverse (λ _ → refl) (λ _ → refl)
    step-node : {v w : Cells.Vertex t} (p : v ≡ w) (u : Q t (F.point v))
      → step (cong F.point p) u ≡ refl
    step-node p u = cong (_∙ refl) (sym (lUnit refl)) ∙ sym (rUnit refl)
    step-edge : (e : Cells.Edge t) (u : Q t (F.point (Cells.source t e)))
      → step (F.edge e) u ≡ k t e (subst (Q t) (F.edge e) u)
    step-edge e u = cong (_∙ refl) (sym (lUnit _)) ∙ sym (rUnit _) ∙ calibration
      where
      lifted : (i : Cubical.Foundations.Prelude.I) → Q t (F.edge e i)
      lifted i = transport-filler (cong (Q t) (F.edge e)) u i
      terminal : Cubical.Foundations.Prelude.I → Q t (F.point (Cells.target t e))
      terminal i = transp (λ j → Q t (F.edge e (i ∨ j))) i (lifted i)
      calibration : (λ i → k t e (terminal i) i) ≡ k t e (subst (Q t) (F.edge e) u)
      calibration j i = k t e (terminal (i ∨ j)) i

    trace : {v w : Cells.Vertex t} {u : Q t (F.point v)} {s : Q t (F.point w)}
      (p : (F.point v , u) ≡ (F.point w , s))
      → cong Path.total p ≡ step (cong fst p) u
    trace p = rUnit _ ∙ cong (_∙ refl) (lUnit _) ∙ sym (Path.trace (λ _ → refl) (λ _ → refl) p)
