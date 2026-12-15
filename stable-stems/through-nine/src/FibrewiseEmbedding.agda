{-# OPTIONS --safe --cubical --guardedness #-}
module FibrewiseEmbedding where

-- A truncated family of maps with constant domain over a simply
-- connected base. Embedding on sections implies embedding in every
-- fibre. This reduces a comparison of loop spaces to a global test.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Connected using (isConnected)
import SectionDescent as D

sections : {X A : Type₀} {B : X → Type₀} →
  ((x : X) → A → B x) → (X → A) → ((x : X) → B x)
sections f s x = f x (s x)

private
  -- Apply the same question to the map on paths, one level lower.
  paths : {X A : Type₀} {B : X → Type₀} (f : (x : X) → A → B x)
    → isEmbedding (sections f) → (a b : A)
    → isEquiv (sections {B = λ x → f x a ≡ f x b}
        (λ x → cong {x = a} {y = b} (f x)))
  paths {X} {A} {B} f e a b = isoToIsEquiv (compIso start (compIso middle end))
    where
    u v : X → A
    u _ = a
    v _ = b
    start : Iso (X → a ≡ b) (u ≡ v)
    start = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)
    middle : Iso (u ≡ v) (sections f u ≡ sections f v)
    middle = equivToIso (cong (sections f) , e u v)
    end : Iso (sections f u ≡ sections f v) ((x : X) → f x a ≡ f x b)
    end = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)

  fibre-set : {A B : Type₀} (f : A → B)
    → ((a b : A) → isEmbedding (cong {x = a} {y = b} f))
    → (y : B) → isSet (fiber f y)
  fibre-set f e y (a , p) z r = J (λ w t → (s : (a , p) ≡ w) → t ≡ s)
    (J (λ b q → isProp (Path (fiber f b) (a , q) (a , q)))
      (subst isProp (sym (PathP≡fibCong {w = a} {x = a} {f = f} refl))
        (isEmbedding→hasPropFibers (e a a) refl)) p refl) r

descend : (n : ℕ) {X A : Type₀} {B : X → Type₀} (c : isConnected 3 X)
  → isOfHLevel (suc n) A → ((x : X) → isOfHLevel (suc n) (B x))
  → (f : (x : X) → A → B x) → isEmbedding (sections f)
  → (x : X) → isEmbedding (f x)
descend zero c a b f e x = isEmbedding-isProp→isSet a (isProp→isSet (b x)) (f x)
descend (suc n) {X} {A} {B} c a b f e x = hasPropFibersOfImage→isEmbedding
  (λ t → isContr→isProp (D.all-fibres c (P t) (sets t) (unique t) x))
  where
  lower : (u v : A) (z : X) → isEmbedding (cong {x = u} {y = v} (f z))
  lower u v = descend n {B = λ z → f z u ≡ f z v} c (a u v)
    (λ z → b z (f z u) (f z v)) (λ z → cong (f z)) (isEquiv→isEmbedding (paths f e u v))

  P : A → X → Type₀
  P t z = fiber (f z) (f z t)

  sets : (t : A) (z : X) → isSet (P t z)
  sets t z = fibre-set (f z) (λ u v → lower u v z) (f z t)

  unique : (t : A) → isContr ((z : X) → P t z)
  unique t = (λ _ → t , refl) , λ s → cong unpack
    (isEmbedding→hasPropFibers e (sections f (λ _ → t))
      ((λ _ → t) , refl) ((λ z → fst (s z)) , funExt (λ z → snd (s z))))
    where
    unpack : fiber (sections f) (sections f (λ _ → t)) → ((z : X) → P t z)
    unpack (u , q) z = u z , funExt⁻ q z
