{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SubstCompositeReindexing where

-- Reindex the literal library composite-transport filler.  The correction
-- is the literal congFunct witness, including its complete filler.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws using (rUnit; congFunct)

private
  hold : ∀ {ℓ} (X : Type ℓ) → I → X → X
  hold X r u = transp (λ _ → X) r u

  point : ∀ {ℓ} {X : Type ℓ} (x : X) (r : I) → x ≡ x
  point x r i = hcomp
    (λ _ → λ { (i = i0) → x ; (i = i1) → x ; (r = i1) → x }) x

  point-fill : ∀ {ℓ} {X : Type ℓ} (x : X) (r : I) → refl ≡ point x r
  point-fill x r j i = hcomp
    (λ _ → λ { (i = i0) → x ; (i = i1) → x
               ; (j = i0) → x ; (r = i1) → x }) x

  point-compose-fill : ∀ {ℓ} {X : Type ℓ} (x : X) → I → I → I → X
  point-compose-fill x r k j = hfill
    (λ _ → λ { (j = i0) → x ; (j = i1) → x ; (r = i1) → x })
    (inS x) k

  point-functor : ∀ {ℓA ℓB} {A : Type ℓA} {B : Type ℓB}
    (f : A → B) (x : A) (r : I)
    → cong f (point x r) ≡ point (f x) r
  point-functor f x r i j = hcomp
    (λ k → λ { (j = i0) → f x ; (j = i1) → f x
               ; (i = i0) → f (point-compose-fill x r k j)
               ; (r = i1) → f x }) (f x)

  module Reflexive {ℓA ℓB ℓC : Level} {A : Type ℓA} {B : Type ℓB}
    (f : A → B) (C : B → Type ℓC) (x : A) (u : C (f x)) where

    source : I → C (f x)
    source r = transp (λ j → C (f (point x r j))) r u
    middle : I → C (f x)
    middle r = transp (λ j → C (point (f x) r j)) r u
    target : I → C (f x)
    target r = hold (C (f x)) r (hold (C (f x)) r u)

    direct : (r : I) → source r ≡ target r
    direct r i = transp (λ j → C (f (point-fill x r (~ i) j))) r
      (hold (C (f x)) (~ i ∨ r) u)
    first : (r : I) → source r ≡ middle r
    first r i = transp (λ j → C (point-functor f x r i j)) r u
    second : (r : I) → middle r ≡ target r
    second r i = transp (λ j → C (point-fill (f x) r (~ i) j)) r
      (hold (C (f x)) (~ i ∨ r) u)

    Coherence : I → Type ℓC
    Coherence r = direct r ≡ first r ∙ second r

    comparison : Coherence i0
    comparison = transport (λ i → Coherence (~ i)) (rUnit refl)

Statement : ∀ {ℓA ℓB ℓC} {A : Type ℓA} {B : Type ℓB}
  (f : A → B) (C : B → Type ℓC)
  {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : C (f x)) → Type ℓC
Statement f C p q u =
  substComposite (C ∘ f) p q u
    ≡ cong (λ r → subst C r u) (congFunct f p q)
      ∙ substComposite C (cong f p) (cong f q) u

reindex : ∀ {ℓA ℓB ℓC} {A : Type ℓA} {B : Type ℓB}
  (f : A → B) (C : B → Type ℓC)
  {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : C (f x))
  → Statement f C p q u
reindex {A = A} f C {x = x} p q u = J
  (λ y p → {z : A} (q : y ≡ z) → Statement f C p q u)
  (λ q → J (λ z q → Statement f C refl q u)
    (Reflexive.comparison f C x u) q) p q
