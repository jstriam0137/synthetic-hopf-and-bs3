{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareMapChangeComposition where

-- Composition coherence for the exact existing square-map/rebase path.
-- This is a consequence of the literal slice-transport composition cube;
-- it does not replace map-change by a different naturality witness.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SubstCommSliceComposition as S

private
  variable ℓX ℓY ℓZ : Level
  data Edge : Type₀ where top bottom outgoing incoming : Edge
  pack : {A : Type ℓX} → A → A → A → A → Edge → A
  pack p q r t top = p
  pack p q r t bottom = q
  pack p q r t outgoing = r
  pack p q r t incoming = t
  Shape : {X : Type ℓX} {n s : X} → (Edge → n ≡ s) → Type ℓX
  Shape e = R.Oriented (e top) (e bottom) (e outgoing) (e incoming)

compose : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  {p q r t p′ q′ r′ t′ : n ≡ s}
  (a : p ≡ p′) (b : q ≡ q′) (c : r ≡ r′) (d : t ≡ t′)
  (cell : R.Oriented p q r t)
  → cong (R.map-square g) (E.map-change f a b c d cell)
      ∙ E.map-change g (cong (cong f) a) (cong (cong f) b)
          (cong (cong f) c) (cong (cong f) d) (R.map-square f cell)
    ≡ E.map-change (g ∘ f) a b c d cell
compose f g a b c d cell = sym (symDistr second mapped-first)
  ∙ cong sym (sym (S.compose Shape middle final
    (λ _ → R.map-square f) (λ _ → R.map-square g) path cell))
  where
  path = λ i → pack (a i) (b i) (c i) (d i)
  middle = λ e → Shape (λ k → cong f (e k))
  final = λ e → Shape (λ k → cong (g ∘ f) (e k))
  first = substCommSlice Shape middle (λ _ → R.map-square f) path cell
  second = substCommSlice middle final (λ _ → R.map-square g) path (R.map-square f cell)
  mapped-first = cong (R.map-square g) first
