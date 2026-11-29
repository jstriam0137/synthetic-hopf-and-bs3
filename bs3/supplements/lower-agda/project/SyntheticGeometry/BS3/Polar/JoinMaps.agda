{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.JoinMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
import Cubical.HITs.Join as J

private
  variable A A′ A″ B B′ B″ C C′ : Type₀

map-id : (x : J.join A B) → J.join→ (λ a → a) (λ b → b) x ≡ x
map-id (J.inl a) = refl
map-id (J.inr b) = refl
map-id (J.push a b i) = refl

map-homotopy : {f f′ : A → A′} {g g′ : B → B′}
  → ((a : A) → f a ≡ f′ a) → ((b : B) → g b ≡ g′ b)
  → (x : J.join A B) → J.join→ f g x ≡ J.join→ f′ g′ x
map-homotopy p q (J.inl a) = cong J.inl (p a)
map-homotopy p q (J.inr b) = cong J.inr (q b)
map-homotopy p q (J.push a b i) j = J.push (p a j) (q b j) i

map-compose : (f : A → A′) (g : B → B′) (f′ : A′ → A″) (g′ : B′ → B″)
  → (x : J.join A B)
  → J.join→ f′ g′ (J.join→ f g x) ≡ J.join→ (λ a → f′ (f a)) (λ b → g′ (g b)) x
map-compose f g f′ g′ (J.inl a) = refl
map-compose f g f′ g′ (J.inr b) = refl
map-compose f g f′ g′ (J.push a b i) = refl

map-equiv : A ≃ A′ → B ≃ B′ → J.join A B ≃ J.join A′ B′
map-equiv f g = isoToEquiv (J.Iso→joinIso (equivToIso f) (equivToIso g))

twist : J.join A (J.join B C) ≃ J.join B (J.join A C)
twist = compEquiv (invEquiv J.joinAssocDirect)
  (compEquiv (map-equiv (isoToEquiv J.join-comm) (idEquiv _)) J.joinAssocDirect)

private
  nested-id : (x : J.join A (J.join B C))
    → J.join→ (λ a → a) (J.join→ (λ b → b) (λ c → c)) x ≡ x
  nested-id x = map-homotopy (λ _ → refl) map-id x ∙ map-id x

  Natural : A ≃ A′ → B ≃ B′ → C ≃ C′ → Type₀
  Natural a b c = (x : J.join _ (J.join _ _))
    → twist .fst (J.join→ (a .fst) (J.join→ (b .fst) (c .fst)) x)
      ≡ J.join→ (b .fst) (J.join→ (a .fst) (c .fst)) (twist .fst x)

abstract
  twist-natural : (a : A ≃ A′) (b : B ≃ B′) (c : C ≃ C′) → Natural a b c
  twist-natural {A′ = A′} {B = B} {B′ = B′} {C = C} {C′ = C′} a b c =
    EquivJ (λ A a → (B : Type₀) (b : B ≃ B′) (C : Type₀) (c : C ≃ C′) → Natural a b c)
      (λ B b C c → EquivJ
        (λ B b → (C : Type₀) (c : C ≃ C′) → Natural (idEquiv A′) b c)
        (λ C c → EquivJ (λ C c → Natural (idEquiv A′) (idEquiv B′) c)
          (λ x → cong (twist .fst) (nested-id x) ∙ sym (nested-id (twist .fst x))) c)
        b C c)
      a B b C c
