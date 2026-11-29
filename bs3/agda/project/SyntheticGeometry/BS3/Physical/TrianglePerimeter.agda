{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.TrianglePerimeter where

-- A fixed three-edge perimeter reads the complete original six-piece
-- attaching word, including all endpoint transports.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F

data Corner {ℓ : Level} : Type ℓ where
  low middle high : Corner
data Side {ℓ : Level} : Type ℓ where
  short next outer : Side
source target : {ℓ : Level} → Side {ℓ} → Corner {ℓ}
source short = low
source next = middle
source outer = low
target short = middle
target next = high
target outer = high
diagram : {ℓ : Level} → R.Diagram ℓ
R.Vertices diagram = Corner
R.Edges diagram = Side
R.source diagram = source
R.target diagram = target
Perimeter : {ℓ : Level} → Type ℓ
Perimeter {ℓ} = R.Realization (diagram {ℓ})

tour : {ℓ : Level} → Circle.S¹ → Perimeter {ℓ}
tour Circle.base = G.vertex low
tour (Circle.loop i) = (G.edge short ∙ G.edge next ∙ sym (G.edge outer)) i

private
  remove-both : {ℓ : Level} {A : Type ℓ} {x y : A} (p : x ≡ y)
    → (refl ∙∙ p ∙∙ refl) ≡ p
  remove-both p j i = doubleCompPath-filler refl p refl (~ j) i
  remove-right : {ℓ : Level} {A : Type ℓ} {x y z : A} (p : x ≡ y) (q : y ≡ z)
    → (p ∙∙ q ∙∙ refl) ≡ p ∙ q
  remove-right p q = doubleCompPath-elim p q refl ∙ sym (rUnit (p ∙ q))
  inverse-outer : {ℓ : Level} {A : Type ℓ} {x y z w : A}
    (p : x ≡ y) (q : y ≡ z) (r : w ≡ z)
    → sym (p ∙∙ q ∙∙ sym r) ≡ r ∙ sym q ∙ sym p
  inverse-outer p q r = cong sym (doubleCompPath-elim p q (sym r))
    ∙ symDistr (p ∙ q) (sym r) ∙ cong (r ∙_) (symDistr p q)

module Triangle {ℓ : Level} (D : R.Diagram ℓ)
  (e₀ e₁ e₂ : R.Edges D)
  (p₀₁ : R.source D e₀ ≡ R.source D e₂)
  (p₁₂ : R.target D e₀ ≡ R.source D e₁)
  (p₂₃ : R.target D e₁ ≡ R.target D e₂) where
  table : F.Morphism (diagram {ℓ}) D
  F.vertices table low = R.source D e₀
  F.vertices table middle = R.target D e₀
  F.vertices table high = R.target D e₁
  F.edges table short = e₀
  F.edges table next = e₁
  F.edges table outer = e₂
  F.left table short = refl
  F.left table next = p₁₂
  F.left table outer = p₀₁
  F.right table short = refl
  F.right table next = refl
  F.right table outer = p₂₃

  view : Perimeter {ℓ} → R.Realization D
  view = F.realize table
  module Words = G.GraphWords (R.source D) (R.target D) using (circle; word)
  raw : Circle.S¹ → R.Realization D
  raw = Words.circle e₀ e₁ e₂ p₀₁ p₁₂ p₂₃

  private
    point : R.Vertices D → R.Realization D
    point = G.vertex
    arrow : (e : R.Edges D) → point (R.source D e) ≡ point (R.target D e)
    arrow = G.edge
    join-word : (point (R.source D e₀) ≡ point (R.target D e₀))
      → (point (R.target D e₀) ≡ point (R.target D e₁))
      → (point (R.target D e₁) ≡ point (R.source D e₀))
      → point (R.source D e₀) ≡ point (R.source D e₀)
    join-word p q r = p ∙ q ∙ r
    words : cong view (G.edge short ∙ G.edge next ∙ sym (G.edge outer))
      ≡ Words.word e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
    words = cong-∙ view (G.edge short) (G.edge next ∙ sym (G.edge outer))
      ∙ cong (cong view (G.edge short) ∙_) (cong-∙ view (G.edge next) (sym (G.edge outer)))
      ∙ cong₃ join-word
          (remove-both (arrow e₀))
          (remove-right (cong point p₁₂) (arrow e₁))
          (inverse-outer (cong point p₀₁) (arrow e₂) (cong point p₂₃))
      ∙ cong (arrow e₀ ∙_) (sym (assoc (cong point p₁₂) (arrow e₁)
          (cong point p₂₃ ∙ sym (arrow e₂) ∙ sym (cong point p₀₁))))

  on-circle : (z : Circle.S¹) → view (tour z) ≡ raw z
  on-circle Circle.base = refl
  on-circle (Circle.loop i) j = words j i
  at-base : on-circle Circle.base ≡ refl
  at-base = refl
