{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.OuterColumns where

-- A right vertex path together with every incident square.  Native
-- squares keep the complete boundary and make postcomposition coherent.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma

private variable ℓA ℓX ℓY ℓZ : Level

record Shape (A : Type ℓA) (X : Type ℓX) : Type (ℓ-max ℓA ℓX) where
  field
    x₀ x₁ : A → X
    y z : X
    left : (a : A) → x₀ a ≡ x₁ a
    incoming : (a : A) → x₀ a ≡ y
    outgoing : (a : A) → x₁ a ≡ z
open Shape

Column : {A : Type ℓA} {X : Type ℓX} → Shape A X → Type (ℓ-max ℓA ℓX)
Column d = Σ (y d ≡ z d) (λ r → (a : _) → Square (left d a) r (incoming d a) (outgoing d a))

post : {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY}
  → (X → Y) → Shape A X → Shape A Y
post f d .x₀ a = f (x₀ d a)
post f d .x₁ a = f (x₁ d a)
post f d .y = f (y d)
post f d .z = f (z d)
post f d .left a = cong f (left d a)
post f d .incoming a = cong f (incoming d a)
post f d .outgoing a = cong f (outgoing d a)

map-column : {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y) {d : Shape A X} → Column d → Column (post f d)
map-column f c .fst = cong f (c .fst)
map-column f c .snd a i j = f (c .snd a i j)

map-compose : {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {d : Shape A X} (c : Column d)
  → map-column g (map-column f c) ≡ map-column (g ∘ f) c
map-compose f g c = refl

map-subst : {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y) {d e : Shape A X} (p : d ≡ e) (c : Column d)
  → map-column f (subst Column p c)
    ≡ subst Column (cong (post f) p) (map-column f c)
map-subst f p c = J
  (λ e p → map-column f (subst Column p c)
    ≡ subst Column (cong (post f) p) (map-column f c))
  (cong (map-column f) (transportRefl c) ∙ sym (transportRefl (map-column f c))) p

contractible : {A : Type ℓA} {X : Type ℓX}
  → isContr X → (d : Shape A X) → isContr (Column d)
contractible h d = isContrΣ (isContr→isContrPath h _ _) λ r →
  isContrΠ λ a → isOfHLevelPathP 0 (isContr→isContrPath h _ _) (left d a) r

pair : {X : Type ℓX} {x y t : X} → x ≡ t → y ≡ t → x ≡ y
pair p q = p ∙ sym q

read : {A : Type ℓA} {X : Type ℓX} {d : Shape A X}
  → Column d → (a b : A)
  → Square (left d a) (left d b)
      (pair (incoming d a) (incoming d b)) (pair (outgoing d a) (outgoing d b))
read c a b i j = pair (λ k → c .snd a k j) (λ k → c .snd b k j) i

reverse : {X : Type ℓX} {a b c d : X}
  {l : a ≡ b} {r : c ≡ d} {p : a ≡ c} {q : b ≡ d}
  → Square l r p q → Square (sym l) (sym r) q p
reverse v i j = v i (~ j)

pair-map : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y t : X} (p : x ≡ t) (q : y ≡ t)
  → cong f (pair p q) ≡ pair (cong f p) (cong f q)
pair-map f p q = congFunct f p (sym q)

-- Both pair markings are part of the boundary of this naturality cube.
read-map : {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y) {d : Shape A X} (c : Column d) (a b : A)
  → PathP (λ k → Square (cong f (left d a)) (cong f (left d b))
      (pair-map f (incoming d a) (incoming d b) k)
      (pair-map f (outgoing d a) (outgoing d b) k))
      (λ i j → f (read c a b i j)) (read (map-column f c) a b)
read-map f c a b k i j = pair-map f (λ t → c .snd a t j) (λ t → c .snd b t j) k i
