{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareEdges where

-- Change the four specified path edges of an oriented square.  This
-- acts on complete untruncated squares in the original target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R

private variable ℓ ℓ' : Level

change : {Y : Type ℓ} {n s : Y}
  {p q r t p' q' r' t' : n ≡ s}
  → p ≡ p' → q ≡ q' → r ≡ r' → t ≡ t'
  → R.Oriented p q r t → R.Oriented p' q' r' t'
change ep eq er et d = transport (λ i → R.Oriented (ep i) (eq i) (er i) (et i)) d

mapped : {X : Type ℓ} {Y : Type ℓ'} (f : X → Y) {n s : X}
  {p q r t : n ≡ s} {p' q' r' t' : f n ≡ f s}
  → cong f p ≡ p' → cong f q ≡ q' → cong f r ≡ r' → cong f t ≡ t'
  → R.Oriented p q r t → R.Oriented p' q' r' t'
mapped f ep eq er et d = change ep eq er et (R.map-square f d)

private
  data Edge : Type₀ where p-edge q-edge r-edge t-edge : Edge
  pack : {A : Type ℓ} → A → A → A → A → Edge → A
  pack p q r t p-edge = p
  pack p q r t q-edge = q
  pack p q r t r-edge = r
  pack p q r t t-edge = t
  Shape : {Y : Type ℓ} {n s : Y} → (Edge → n ≡ s) → Type ℓ
  Shape e = R.Oriented (e p-edge) (e q-edge) (e r-edge) (e t-edge)

compose-change : {Y : Type ℓ} {n s : Y}
  {p q r t p' q' r' t' p'' q'' r'' t'' : n ≡ s}
  (a : p ≡ p') (b : q ≡ q') (c : r ≡ r') (d : t ≡ t')
  (a' : p' ≡ p'') (b' : q' ≡ q'') (c' : r' ≡ r'') (d' : t' ≡ t'')
  (z : R.Oriented p q r t)
  → change a' b' c' d' (change a b c d z)
    ≡ change (a ∙ a') (b ∙ b') (c ∙ c') (d ∙ d') z
compose-change a b c d a' b' c' d' z = sym
  (substComposite Shape (λ i → pack (a i) (b i) (c i) (d i))
    (λ i → pack (a' i) (b' i) (c' i) (d' i)) z)

map-change : {X : Type ℓ} {Y : Type ℓ'} (f : X → Y) {n s : X}
  {p q r t p' q' r' t' : n ≡ s}
  (a : p ≡ p') (b : q ≡ q') (c : r ≡ r') (d : t ≡ t')
  (z : R.Oriented p q r t)
  → R.map-square f (change a b c d z)
    ≡ change (cong (cong f) a) (cong (cong f) b)
       (cong (cong f) c) (cong (cong f) d) (R.map-square f z)
map-change f a b c d z = sym (substCommSlice Shape
  (λ e → Shape (λ k → cong f (e k))) (λ _ → R.map-square f)
  (λ i → pack (a i) (b i) (c i) (d i)) z)

extend-two : {Y : Type ℓ} {n s : Y}
  {p q r t p' q' r' t' r'' t'' : n ≡ s}
  (a : p ≡ p') (b : q ≡ q') (c : r ≡ r') (d : t ≡ t')
  (c' : r' ≡ r'') (d' : t' ≡ t'') (z : R.Oriented p q r t)
  → change refl refl c' d' (change a b c d z)
    ≡ change a b (c ∙ c') (d ∙ d') z
extend-two a b c d c' d' z = compose-change a b c d refl refl c' d' z
  ∙ (λ i → change (rUnit a (~ i)) (rUnit b (~ i)) (c ∙ c') (d ∙ d') z)
