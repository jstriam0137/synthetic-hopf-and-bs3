{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MeridianReindexing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Physical.MixedMeridians as Mixed

private
  variable ℓN ℓU ℓQ : Level
  join-id : {N : Type ℓN} {Q : Type ℓQ} (z : Jn.join N Q)
    → Jn.join→ (λ n → n) (λ q → q) z ≡ z
  join-id (Jn.inl n) = refl
  join-id (Jn.inr q) = refl
  join-id (Jn.push n q i) = refl

  cancel : {ℓ : Level} {X : Type ℓ} (g : X → X) (h : (x : X) → g x ≡ x)
    {x y : X} (p : x ≡ y)
    → sym (h x) ∙ cong g p ≡ p ∙ sym (h y)
  cancel g h {x = x} = J
    (λ y p → sym (h x) ∙ cong g p ≡ p ∙ sym (h y))
    (sym (rUnit (sym (h x))) ∙ lUnit (sym (h x)))

record Image {N : Type ℓN} {U : Type ℓU} {Q R : Type ℓQ}
  (view : U → Q) (g : Q ≃ R) : Type (ℓ-max ℓN (ℓ-max ℓU ℓQ)) where
  field
    rim : (z : Jn.join N U)
      → Jn.join→ (λ n → n) (λ u → g .fst (view u)) z
        ≡ Jn.join→ (λ n → n) (g .fst) (Jn.join→ (λ n → n) view z)
    normal : (n : N) → rim (Jn.inl n) ≡ refl
    transverse : (u : U) → rim (Jn.inr u) ≡ refl
    meridian : (q : Q) (m : (u : U) → view u ≡ q) (z : Jn.join N U)
      → rim z ∙ cong (Jn.join→ (λ n → n) (g .fst)) (Mixed.path view q m z)
        ≡ Mixed.path (λ u → g .fst (view u)) (g .fst q)
          (λ u → cong (g .fst) (m u)) z

private
  identity-image : {N : Type ℓN} {U : Type ℓU} {Q : Type ℓQ}
    (view : U → Q) → Image {N = N} view (idEquiv Q)
  identity-image view .Image.rim z = sym (join-id (Jn.join→ (λ n → n) view z))
  identity-image view .Image.normal n = refl
  identity-image view .Image.transverse u = refl
  identity-image view .Image.meridian q m z =
    cancel (Jn.join→ (λ n → n) (λ q → q)) join-id (Mixed.path view q m z)
      ∙ sym (rUnit (Mixed.path view q m z))

image : {N : Type ℓN} {U : Type ℓU} {Q R : Type ℓQ}
  (view : U → Q) (g : Q ≃ R) → Image {N = N} view g
image {N = N} {U = U} view g = EquivJ
  (λ Q g → (view : U → Q) → Image {N = N} view g) identity-image g view

record Source {N : Type ℓN} {D E : Type ℓU} {Q : Type ℓQ}
  (view : E → Q) (e : D ≃ E) : Type (ℓ-max ℓN (ℓ-max ℓU ℓQ)) where
  field
    rim : (z : Jn.join N D)
      → Jn.join→ (λ n → n) view (Jn.join→ (λ n → n) (e .fst) z)
        ≡ Jn.join→ (λ n → n) (λ d → view (e .fst d)) z
    normal : (n : N) → rim (Jn.inl n) ≡ refl
    transverse : (d : D) → rim (Jn.inr d) ≡ refl
    meridian : (q : Q) (m : (u : E) → view u ≡ q) (z : Jn.join N D)
      → rim z ∙ Mixed.path (λ d → view (e .fst d)) q (λ d → m (e .fst d)) z
        ≡ Mixed.path view q m (Jn.join→ (λ n → n) (e .fst) z)

private
  over-constant : ∀ {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′}
    (f : X → Y) (q : Y) (h : (z : X) → f z ≡ q)
    {x y : X} (p : x ≡ y) → cong f p ∙ h y ≡ h x
  over-constant f q h {x = x} = J
    (λ y p → cong f p ∙ h y ≡ h x) (sym (lUnit (h x)))

  identity-source : {N : Type ℓN} {E : Type ℓU} {Q : Type ℓQ}
    (view : E → Q) → Source {N = N} view (idEquiv E)
  identity-source view .Source.rim z = cong (Jn.join→ (λ n → n) view) (join-id z)
  identity-source view .Source.normal n = refl
  identity-source view .Source.transverse d = refl
  identity-source view .Source.meridian q m z =
    over-constant (Jn.join→ (λ n → n) view) (Jn.inr q) (Mixed.path view q m) (join-id z)

source : {N : Type ℓN} {D E : Type ℓU} {Q : Type ℓQ}
  (view : E → Q) (e : D ≃ E) → Source {N = N} view e
source {N = N} view e = EquivJ (λ D e → Source {N = N} view e) (identity-source view) e
