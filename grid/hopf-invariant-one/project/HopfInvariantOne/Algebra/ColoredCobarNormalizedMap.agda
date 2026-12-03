{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarNormalizedMap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base

-- A unit or a positive-degree basis element in a tensor slot.
data Slot (A : Type₀) : Type₀ where
  unit : Slot A
  pos : A → Slot A

-- combine a b lists all input basis elements whose reduced
-- coproduct contains output a ⊗ b, counting repetitions modulo two.
-- The chain-map equation holds independently of coassociativity.
module At (A Color : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR)

  N = List A → V .fst
  Slots = List (Slot A) → V .fst
  -- A nonempty colored row has its first vertex and one pair
  -- (tensor slot, next vertex) for every consecutive pair of vertices.
  Row = List (Slot A × Color)
  C = Color → Row → V .fst
  slots : Row → List (Slot A)
  slots [] = []
  slots ((u , d) ∷ xs) = u ∷ slots xs

  total : (A → V .fst) → List A → V .fst
  total f [] = 0g
  total f (a ∷ as) = f a + total f as

  endpoint : Slot A → V .fst → V .fst
  endpoint unit v = v
  endpoint (pos a) v = 0g
  product : Slot A → Slot A → (Slot A → V .fst) → V .fst
  product unit y f = f y
  product (pos a) unit f = f (pos a)
  product (pos a) (pos b) f = total (λ c → f (pos c)) (combine a b)

  -- Each internal vertex is removed and the two incident slots are
  -- combined. The two end vertices are removed by the counit.
  rest : C → Color → Slot A → Color → Row → V .fst
  rest f c u d [] = endpoint u (f c [])
  rest f c u d ((v , e) ∷ xs) = product u v (λ w → f c ((w , e) ∷ xs))
    + rest (λ i ys → f c ((u , i) ∷ ys)) d v e xs
  δ : C → C
  δ f c [] = 0g
  δ f c ((u , d) ∷ xs) = endpoint u (f d xs) + rest f c u d xs

  positive-rest : N → A → List A → V .fst
  positive-rest f a [] = 0g
  positive-rest f a (b ∷ xs) = total (λ u → f (u ∷ xs)) (combine a b)
    + positive-rest (λ ys → f (a ∷ ys)) b xs
  ∂ : N → N
  ∂ f [] = 0g
  ∂ f (a ∷ xs) = positive-rest f a xs

  read : N → Slots
  read f [] = f []
  read f (unit ∷ xs) = 0g
  read f (pos a ∷ xs) = read (λ ys → f (a ∷ ys)) xs
  include : N → C
  include f c xs = read f (slots xs)

  private
    total-zero : (xs : List A) → total (λ _ → 0g) xs ≡ 0g
    total-zero [] = refl
    total-zero (a ∷ as) = +IdL _ ∙ total-zero as
    product-zero : (u v : Slot A) → product u v (λ _ → 0g) ≡ 0g
    product-zero unit v = refl
    product-zero (pos a) unit = refl
    product-zero (pos a) (pos b) = total-zero (combine a b)
    endpoint-zero : ∀ u → endpoint u 0g ≡ 0g
    endpoint-zero unit = refl
    endpoint-zero (pos a) = refl
    rest-zero : ∀ c u d xs → rest (λ _ _ → 0g) c u d xs ≡ 0g
    rest-zero c u d [] = endpoint-zero u
    rest-zero c u d ((v , e) ∷ xs) = cong₂ _+_ (product-zero u v) (rest-zero d v e xs) ∙ +IdL 0g
    read-add : ∀ f g xs → read (λ t → f t + g t) xs ≡ read f xs + read g xs
    read-add f g [] = refl
    read-add f g (unit ∷ xs) = sym (+IdL 0g)
    read-add f g (pos a ∷ xs) = read-add (λ t → f (a ∷ t)) (λ t → g (a ∷ t)) xs
    read-total : ∀ (f : A → N) xs ys → total (λ a → read (f a) xs) ys ≡ read (λ t → total (λ a → f a t) ys) xs
    read-total f [] ys = refl
    read-total f (unit ∷ xs) ys = total-zero ys
    read-total f (pos a ∷ xs) ys = read-total (λ b t → f b (a ∷ t)) xs ys
    unit-rest : ∀ f c d xs → rest (include f) c unit d xs ≡ include f d xs
    unit-rest f c d [] = refl
    unit-rest f c d ((u , e) ∷ xs) = cong (include f c ((u , e) ∷ xs) +_) (rest-zero d u e xs) ∙ +IdR _
    normalized-rest : ∀ f c a d xs → rest (include f) c (pos a) d xs ≡ read (positive-rest f a) (slots xs)
    normalized-rest f c a d [] = refl
    normalized-rest f c a d ((unit , e) ∷ xs) = cong (include (λ t → f (a ∷ t)) e xs +_)
      (unit-rest (λ t → f (a ∷ t)) d e xs) ∙ twice _
    normalized-rest f c a d ((pos b , e) ∷ xs) = cong₂ _+_
      (read-total (λ z t → f (z ∷ t)) (slots xs) (combine a b))
      (normalized-rest (λ t → f (a ∷ t)) d b e xs)
      ∙ sym (read-add (λ t → total (λ z → f (z ∷ t)) (combine a b))
        (positive-rest (λ t → f (a ∷ t)) b) (slots xs))

  -- The actual same-tensor map to every color set is a cochain map,
  -- including length zero and the unital terms at both endpoints.
  chain-map : ∀ f c xs → δ (include f) c xs ≡ include (∂ f) c xs
  chain-map f c [] = refl
  chain-map f c ((unit , d) ∷ xs) = cong (include f d xs +_) (unit-rest f c d xs) ∙ twice _
  chain-map f c ((pos a , d) ∷ xs) = +IdL _ ∙ normalized-rest f c a d xs
