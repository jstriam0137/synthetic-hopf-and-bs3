{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SubstCompositeUnits where

-- Exact unit laws for the standard composite-transport witness.  The
-- corrections are the library's original left and right unit paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)

private
  module Reflexive {ℓA ℓB : Level} {A : Type ℓA}
    (B : A → Type ℓB) (x : A) (u : B x) where

    hold : I → B x → B x
    hold r v = transp (λ _ → B x) r v

    point : (r : I) → x ≡ x
    point r i = hcomp
      (λ _ → λ { (i = i0) → x ; (i = i1) → x ; (r = i1) → x }) x

    point-fill : (r : I) → refl ≡ point r
    point-fill r j i = hcomp
      (λ _ → λ { (i = i0) → x ; (i = i1) → x
                 ; (j = i0) → x ; (r = i1) → x }) x

    point-compose-fill : (r : I) → refl ≡ point r
    point-compose-fill r j i = hfill
      (λ _ → λ { (i = i0) → x ; (i = i1) → x ; (r = i1) → x })
      (inS x) j

    whole : (r : I) → B x → B x
    whole r v = transp (λ j → B (point r j)) r v

    composite : (r : I) → whole r u ≡ hold r (hold r u)
    composite r i = transp (λ j → B (point-fill r (~ i) j)) r
      (hold (~ i ∨ r) u)

    left-tail : (r : I) → hold r (hold r u) ≡ hold r u
    left-tail r i = hold r (hold (i ∨ r) u)

    right-tail : (r : I) → hold r (hold r u) ≡ hold r u
    right-tail r i = hold (i ∨ r) (hold r u)

    left-correction : (r : I) → whole r u ≡ hold r u
    left-correction r i = transp (λ j → B (point-fill r (~ i) j)) r u

    right-correction : (r : I) → whole r u ≡ hold r u
    right-correction r i = transp (λ j → B (point-compose-fill r (~ i) j)) r u

    LeftCoherence : I → Type ℓB
    LeftCoherence r = composite r ∙ left-tail r ≡ left-correction r

    RightCoherence : I → Type ℓB
    RightCoherence r = composite r ∙ right-tail r ≡ right-correction r

    left-base : LeftCoherence i0
    left-base = transport (λ i → LeftCoherence (~ i)) (sym (rUnit refl))

    right-base : RightCoherence i0
    right-base = transport (λ i → RightCoherence (~ i)) (sym (rUnit refl))

LeftUnit : ∀ {ℓA ℓB} {A : Type ℓA} (B : A → Type ℓB)
  {x y : A} (p : x ≡ y) (u : B x) → Type ℓB
LeftUnit B p u =
  substComposite B refl p u ∙ cong (subst B p) (transportRefl u)
    ≡ cong (λ q → subst B q u) (sym (lUnit p))

RightUnit : ∀ {ℓA ℓB} {A : Type ℓA} (B : A → Type ℓB)
  {x y : A} (p : x ≡ y) (u : B x) → Type ℓB
RightUnit B p u =
  substComposite B p refl u ∙ transportRefl (subst B p u)
    ≡ cong (λ q → subst B q u) (sym (rUnit p))

left : ∀ {ℓA ℓB} {A : Type ℓA} (B : A → Type ℓB)
  {x y : A} (p : x ≡ y) (u : B x) → LeftUnit B p u
left B {x = x} p u = J (λ y p → LeftUnit B p u)
  (Reflexive.left-base B x u) p

right : ∀ {ℓA ℓB} {A : Type ℓA} (B : A → Type ℓB)
  {x y : A} (p : x ≡ y) (u : B x) → RightUnit B p u
right B {x = x} p u = J (λ y p → RightUnit B p u)
  (Reflexive.right-base B x u) p
