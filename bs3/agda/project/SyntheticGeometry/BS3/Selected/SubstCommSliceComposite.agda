{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SubstCommSliceComposite where

-- The exact standard slice naturality square commutes with the exact
-- standard composite-transport square.  No alternative slide or chosen
-- transport coherence is substituted for those library definitions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws using (rUnit)

private
  module Reflexive {ℓA ℓB ℓC : Level} {A : Type ℓA}
    (B : A → Type ℓB) (C : A → Type ℓC)
    (F : (a : A) → B a → C a) (x : A) (u : B x) where

    hold : ∀ {ℓ} (X : Type ℓ) → I → X → X
    hold X r v = transp (λ _ → X) r v

    point : (r : I) → x ≡ x
    point r i = hcomp
      (λ _ → λ { (i = i0) → x ; (i = i1) → x ; (r = i1) → x }) x

    point-fill : (r : I) → refl ≡ point r
    point-fill r j i = hcomp
      (λ _ → λ { (i = i0) → x ; (i = i1) → x
                 ; (j = i0) → x ; (r = i1) → x }) x

    whole : ∀ {ℓ} (D : A → Type ℓ) → I → D x → D x
    whole D r v = transp (λ j → D (point r j)) r v

    composite : ∀ {ℓ} (D : A → Type ℓ) (r : I) (v : D x)
      → whole D r v ≡ hold (D x) r (hold (D x) r v)
    composite D r v i = transp (λ j → D (point-fill r (~ i) j)) r
      (hold (D x) (~ i ∨ r) v)

    direct : (r : I) → whole C r (F x u) ≡ F x (whole B r u)
    direct r i = transp (λ j → C (point r (i ∨ j))) (i ∨ r)
      (F (point r i)
        (transp (λ j → B (point r (i ∧ j))) (~ i ∨ r) u))

    flat : (r : I) (v : B x)
      → hold (C x) r (F x v) ≡ F x (hold (B x) r v)
    flat r v i = hold (C x) (i ∨ r) (F x (hold (B x) (~ i ∨ r) v))

    Coherence : I → Type ℓC
    Coherence r =
      direct r ∙ cong (F x) (composite B r u)
        ≡ composite C r (F x u)
          ∙ cong (hold (C x) r) (flat r u)
          ∙ flat r (hold (B x) r u)

    comparison : Coherence i0
    comparison = transport (λ i → Coherence (~ i))
      (cong (refl ∙_) (rUnit refl))

Statement : ∀ {ℓA ℓB ℓC} {A : Type ℓA}
  (B : A → Type ℓB) (C : A → Type ℓC)
  (F : (a : A) → B a → C a)
  {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : B x) → Type ℓC
Statement B C F {x = x} {z = z} p q u =
  substCommSlice B C F (p ∙ q) u
    ∙ cong (F z) (substComposite B p q u)
    ≡ substComposite C p q (F x u)
      ∙ cong (subst C q) (substCommSlice B C F p u)
      ∙ substCommSlice B C F q (subst B p u)

composite : ∀ {ℓA ℓB ℓC} {A : Type ℓA}
  (B : A → Type ℓB) (C : A → Type ℓC)
  (F : (a : A) → B a → C a)
  {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : B x)
  → Statement B C F p q u
composite {A = A} B C F {x = x} p q u = J
  (λ y p → {z : A} (q : y ≡ z) → Statement B C F p q u)
  (λ q → J (λ z q → Statement B C F refl q u)
    (Reflexive.comparison B C F x u) q) p q
