{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.FunctorialConcatenation where

-- Coherence of the retained Cubical congFunct witness.  The comparison
-- is made in the contractible space of a composite edge together with
-- its complete composition square, never in a fixed square type.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

private variable ℓ ℓ′ ℓ″ : Level

Composite : {X : Type ℓ} {x y z : X} → x ≡ y → y ≡ z → Type ℓ
Composite {x = x} {z = z} p q = Σ[ r ∈ x ≡ z ] Square p r refl q

contractible : {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → isContr (Composite p q)
contractible {x = x} p q = isContrSinglP (λ i → x ≡ q i) p

canonical : {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : y ≡ z) → Composite p q
canonical p q = p ∙ q , compPath-filler p q

map : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x y z : X} {p : x ≡ y} {q : y ≡ z}
  → Composite p q → Composite (cong f p) (cong f q)
map f (r , square) = cong f r , λ i j → f (square i j)

functor : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → map f (canonical p q) ≡ canonical (cong f p) (cong f q)
functor f p q k .fst = congFunct f p q k
functor f p q k .snd i j = congFunct-filler f p q j k i

composition : {X : Type ℓ} {Y : Type ℓ′} {Z : Type ℓ″}
  (f : X → Y) (g : Y → Z) {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → congFunct (g ∘ f) p q
    ≡ cong (cong g) (congFunct f p q) ∙ congFunct g (cong f p) (cong f q)
composition f g p q = cong (cong fst)
    (isContr→isProp (isContr→isContrPath (contractible (cong (g ∘ f) p) (cong (g ∘ f) q)) _ _)
      (functor (g ∘ f) p q) (cong (map g) (functor f p q) ∙ functor g (cong f p) (cong f q)))
  ∙ congFunct fst (cong (map g) (functor f p q)) (functor g (cong f p) (cong f q))

with-tail : {X : Type ℓ} {Y : Type ℓ′} {Z : Type ℓ″}
  (f : X → Y) (g : Y → Z) {x y z : X} (p : x ≡ y) (q : y ≡ z)
  {r : g (f x) ≡ g (f z)} (tail : cong (g ∘ f) p ∙ cong (g ∘ f) q ≡ r)
  → congFunct (g ∘ f) p q ∙ tail
    ≡ cong (cong g) (congFunct f p q)
      ∙ (congFunct g (cong f p) (cong f q) ∙ tail)
with-tail f g p q tail = cong (_∙ tail) (composition f g p q)
  ∙ sym (assoc (cong (cong g) (congFunct f p q)) (congFunct g (cong f p) (cong f q)) tail)
