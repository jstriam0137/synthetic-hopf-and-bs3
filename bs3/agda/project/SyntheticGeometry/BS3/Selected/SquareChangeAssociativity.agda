{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareChangeAssociativity where

-- Associativity of the literal four-edge compose-change witness,
-- retaining the four prescribed associator paths of the edge gauges.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SubstCompositeAssociativity as Transport

private
  variable ℓ : Level
  data Edge : Type₀ where top bottom outgoing incoming : Edge
  pack : {A : Type ℓ} → A → A → A → A → Edge → A
  pack p q r t top = p
  pack p q r t bottom = q
  pack p q r t outgoing = r
  pack p q r t incoming = t
  Shape : {X : Type ℓ} {n s : X} → (Edge → n ≡ s) → Type ℓ
  Shape e = R.Oriented (e top) (e bottom) (e outgoing) (e incoming)
  reverse-three : {X : Type ℓ} {w x y z : X}
    (p : w ≡ x) (q : x ≡ y) (r : y ≡ z)
    → sym (p ∙ q ∙ r) ≡ sym r ∙ sym q ∙ sym p
  reverse-three p q r = symDistr p (q ∙ r)
    ∙ cong (_∙ sym p) (symDistr q r)
    ∙ sym (assoc (sym r) (sym q) (sym p))

associate : {X : Type ℓ} {n s : X}
  {p₀ q₀ r₀ t₀ p₁ q₁ r₁ t₁ p₂ q₂ r₂ t₂ p₃ q₃ r₃ t₃ : n ≡ s}
  (a : p₀ ≡ p₁) (b : q₀ ≡ q₁) (c : r₀ ≡ r₁) (d : t₀ ≡ t₁)
  (a′ : p₁ ≡ p₂) (b′ : q₁ ≡ q₂) (c′ : r₁ ≡ r₂) (d′ : t₁ ≡ t₂)
  (a″ : p₂ ≡ p₃) (b″ : q₂ ≡ q₃) (c″ : r₂ ≡ r₃) (d″ : t₂ ≡ t₃)
  (cell : R.Oriented p₀ q₀ r₀ t₀)
  → cong (E.change a″ b″ c″ d″) (E.compose-change a b c d a′ b′ c′ d′ cell)
      ∙ E.compose-change (a ∙ a′) (b ∙ b′) (c ∙ c′) (d ∙ d′) a″ b″ c″ d″ cell
      ∙ (λ i → E.change (assoc a a′ a″ (~ i)) (assoc b b′ b″ (~ i))
          (assoc c c′ c″ (~ i)) (assoc d d′ d″ (~ i)) cell)
    ≡ E.compose-change a′ b′ c′ d′ a″ b″ c″ d″ (E.change a b c d cell)
      ∙ E.compose-change a b c d (a′ ∙ a″) (b′ ∙ b″) (c′ ∙ c″) (d′ ∙ d″) cell
associate a b c d a′ b′ c′ d′ a″ b″ c″ d″ cell =
  sym (reverse-three gauge first second)
    ∙ cong sym (Transport.associate Shape p q r cell)
    ∙ symDistr third fourth
  where
  p = λ i → pack (a i) (b i) (c i) (d i)
  q = λ i → pack (a′ i) (b′ i) (c′ i) (d′ i)
  r = λ i → pack (a″ i) (b″ i) (c″ i) (d″ i)
  gauge = cong (λ v → subst Shape v cell) (assoc p q r)
  first = substComposite Shape (p ∙ q) r cell
  second = cong (subst Shape r) (substComposite Shape p q cell)
  third = substComposite Shape p (q ∙ r) cell
  fourth = substComposite Shape q r (subst Shape p cell)
