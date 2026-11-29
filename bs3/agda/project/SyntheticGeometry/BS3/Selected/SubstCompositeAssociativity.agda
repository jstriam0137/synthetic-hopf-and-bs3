{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SubstCompositeAssociativity where

-- Associativity for the literal standard composite-transport witness,
-- with the literal standard path associator as its base correction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws using (assoc; rUnit)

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
    point-compose-fill r k j = hfill
      (λ _ → λ { (j = i0) → x ; (j = i1) → x ; (r = i1) → x })
      (inS x) k

    right : (r : I) → x ≡ x
    right r i = hcomp
      (λ k → λ { (i = i0) → x ; (i = i1) → point r k ; (r = i1) → x }) x
    left : (r : I) → x ≡ x
    left r i = hcomp
      (λ _ → λ { (i = i0) → x ; (i = i1) → x ; (r = i1) → x }) (point r i)
    associator : (r : I) → right r ≡ left r
    associator r k i = hcomp
      (λ j → λ { (i = i0) → x ; (i = i1) → point-fill r (~ k) j
                 ; (r = i1) → x }) (point-compose-fill r k i)

    left-fill : (r : I)
      → PathP (λ j → point r (~ j) ≡ x) refl (left r)
    left-fill r s j = hcomp
      (λ _ → λ { (j = i0) → point r (~ s) ; (j = i1) → x
                 ; (s = i0) → x ; (r = i1) → x }) (point r (j ∨ ~ s))
    right-fill : (r : I) → point r ≡ right r
    right-fill r s j = hcomp
      (λ k → λ { (j = i0) → x ; (j = i1) → point r k
                 ; (s = i0) → point r (j ∧ k) ; (r = i1) → x }) x

    whole : (r : I) → B x → B x
    whole r v = transp (λ j → B (point r j)) r v
    source : I → B x
    source r = transp (λ j → B (right r j)) r u
    middle : I → B x
    middle r = transp (λ j → B (left r j)) r u

    base-composite : (r : I) (v : B x) → whole r v ≡ hold r (hold r v)
    base-composite r v i = transp (λ j → B (point-fill r (~ i) j)) r
      (hold (~ i ∨ r) v)
    correction : (r : I) → source r ≡ middle r
    correction r i = transp (λ j → B (associator r i j)) r u
    left-composite : (r : I) → middle r ≡ hold r (whole r u)
    left-composite r i = transp (λ j → B (left-fill r (~ i) j)) r
      (transp (λ j → B (point r (i ∧ j))) (~ i ∨ r) u)
    right-composite : (r : I) → source r ≡ whole r (hold r u)
    right-composite r i = transp (λ j → B (right-fill r (~ i) j)) r
      (hold (~ i ∨ r) u)

    Coherence : I → Type ℓB
    Coherence r = correction r ∙ left-composite r
        ∙ cong (hold r) (base-composite r u)
      ≡ right-composite r ∙ base-composite r (hold r u)

    comparison : Coherence i0
    comparison = transport (λ i → Coherence (~ i))
      (cong (refl ∙_) (sym (rUnit refl)))

Statement : ∀ {ℓA ℓB} {A : Type ℓA} (B : A → Type ℓB)
  {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) (u : B x)
  → Type ℓB
Statement B p q r u =
  cong (λ s → subst B s u) (assoc p q r)
    ∙ substComposite B (p ∙ q) r u
    ∙ cong (subst B r) (substComposite B p q u)
  ≡ substComposite B p (q ∙ r) u
    ∙ substComposite B q r (subst B p u)

associate : ∀ {ℓA ℓB} {A : Type ℓA} (B : A → Type ℓB)
  {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) (u : B x)
  → Statement B p q r u
associate {A = A} B {x = x} p q r u = J
  (λ y p → {z w : A} (q : y ≡ z) (r : z ≡ w) → Statement B p q r u)
  (λ q r → J
    (λ z q → {w : A} (r : z ≡ w) → Statement B refl q r u)
    (λ r → J (λ w r → Statement B refl refl r u)
      (Reflexive.comparison B x u) r) q r) p q r
