{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.JoinAssociatorNaturality where

-- Naturality of the actual direct join associator, including its
-- two-dimensional constructor.  The comparison is relative to all four
-- edges of that constructor; no truncation of either join is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
import Cubical.HITs.Join as J

private
  variable ℓ ℓ' ℓ'' ℓ₁ ℓ₂ ℓ₃ : Level
  hcomp-natural : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {φ : I}
    (u : I → Partial φ A) (u₀ : A [ φ ↦ u i0 ])
    → f (hcomp u (outS u₀)) ≡ hcomp (λ k o → f (u k o)) (f (outS u₀))
  hcomp-natural f {φ} u u₀ i = hcomp
    (λ j → λ { (i = i0) → f (hfill u u₀ j)
              ; (i = i1) → hfill (λ k o → f (u k o)) (inS (f (outS u₀))) j
              ; (φ = i1) → f (u j 1=1) }) (f (outS u₀))

module Maps {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''}
  {A' : Type ℓ₁} {B' : Type ℓ₂} {C' : Type ℓ₃}
  (f : A → A') (g : B → B') (h : C → C') where
  left : J.join (J.join A B) C → J.join (J.join A' B') C'
  left = J.join→ (J.join→ f g) h
  right : J.join A (J.join B C) → J.join A' (J.join B' C')
  right = J.join→ f (J.join→ g h)
  back : J.join A (J.join B C) → J.join (J.join A B) C
  back = invEq J.joinAssocDirect
  back' : J.join A' (J.join B' C') → J.join (J.join A' B') C'
  back' = invEq J.joinAssocDirect

  natural : (x : J.join A (J.join B C)) → back' (right x) ≡ left (back x)
  natural (J.inl a) = refl
  natural (J.inr (J.inl b)) = refl
  natural (J.inr (J.inr c)) = refl
  natural (J.inr (J.push b c j)) = refl
  natural (J.push a (J.inl b) i) = refl
  natural (J.push a (J.inr c) i) = refl
  natural (J.push a (J.push b c j) i) k = hcomp-natural left
    (λ q → λ { (i = i0) → J.push (J.inl a) c (j ∧ ~ q)
              ; (i = i1) → J.push (J.inr b) c j
              ; (j = i0) → J.inl (J.push a b i)
              ; (j = i1) → J.push (J.inl a) c (i ∨ ~ q) })
    (inS (J.push (J.push a b i) c j)) (~ k)
