{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberRightCohomology where

-- Right-factor quotient compatibility on full EM (or other homogeneous)
-- mapping types.  The symmetry square is the one used in the equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙; inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→; ⋀CommIso; ⋀→∙Homogeneous≡)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberEquivalence as CE
import HopfInvariantOne.Geometry.SmashCofiberSpace as S

private variable ℓ : Level

QuotientCompatibility : (A : Pointed ℓ) {B B' : Pointed ℓ} (g : B →∙ B')
  → cofib∙ ((idfun∙ A ⋀→∙ g) .fst) ≃∙ (A ⋀∙ cofib∙ (g .fst)) → Type (ℓ-suc ℓ)
QuotientCompatibility {ℓ = ℓ} A g e = (Z : Pointed ℓ) → isHomogeneous Z
  → (F : (A ⋀∙ cofib∙ (g .fst)) →∙ Z)
  → (F ∘∙ ≃∙map e) ∘∙ C.PointedArrow.quotient (idfun∙ A ⋀→∙ g)
    ≡ F ∘∙ (idfun∙ A ⋀→∙ C.PointedArrow.quotient g)

module Strict (A B : Pointed ℓ) {T : Type ℓ} (g : typ B → T) where
  private
    target : Pointed ℓ
    target = T , g (pt B)

    strict-map : B →∙ target
    strict-map = g , refl

    square : (x : typ (A ⋀∙ B))
      → ⋀comm→ ((idfun∙ A ⋀→∙ strict-map) .fst x)
        ≡ (strict-map ⋀→∙ idfun∙ A) .fst (⋀comm→ x)
    square x i = ⋀comm-sq (idfun∙ A) strict-map i .fst x

    swap-cofiber : cofib∙ ((idfun∙ A ⋀→∙ strict-map) .fst)
      ≃∙ cofib∙ ((strict-map ⋀→∙ idfun∙ A) .fst)
    swap-cofiber = CE.Construction.cofiberEquiv
      ((idfun∙ A ⋀→∙ strict-map) .fst) ((strict-map ⋀→∙ idfun∙ A) .fst)
      (isoToEquiv ⋀CommIso) (isoToEquiv ⋀CommIso) square

  cofiberSmashEquiv : cofib∙ ((idfun∙ A ⋀→∙ strict-map) .fst) ≃∙ (A ⋀∙ cofib∙ g)
  cofiberSmashEquiv = compEquiv∙ swap-cofiber
    (compEquiv∙ (S.Strict.cofiberSmashEquiv B A g) (isoToEquiv ⋀CommIso , refl))

  forward-product : (a : typ A) (b : T)
    → cofiberSmashEquiv .fst .fst (inr (inr (a , b))) ≡ inr (a , inr b)
  forward-product a b = cong ⋀comm→ (S.Strict.forward-product B A g b a)

  compatible : QuotientCompatibility A strict-map cofiberSmashEquiv
  compatible Z homogeneous F = ⋀→∙Homogeneous≡ homogeneous
    (λ a b → cong (F .fst) (forward-product a b))

compatibleEquivalence : (A : Pointed ℓ) {B B' : Pointed ℓ} (g : B →∙ B')
  → Σ[ e ∈ (cofib∙ ((idfun∙ A ⋀→∙ g) .fst) ≃∙ (A ⋀∙ cofib∙ (g .fst))) ]
      QuotientCompatibility A g e
compatibleEquivalence A {B = B} {B' = B'} g = →∙J
  (λ b' g → Σ[ e ∈ (cofib∙ ((idfun∙ A ⋀→∙ g) .fst) ≃∙ (A ⋀∙ cofib∙ (g .fst))) ]
    QuotientCompatibility A g e)
  (λ g → Strict.cofiberSmashEquiv A B g , Strict.compatible A B g) g

module Construction (A : Pointed ℓ) {B B' : Pointed ℓ} (g : B →∙ B') where
  equivalence : cofib∙ ((idfun∙ A ⋀→∙ g) .fst) ≃∙ (A ⋀∙ cofib∙ (g .fst))
  equivalence = compatibleEquivalence A g .fst

  quotient-compatibility : QuotientCompatibility A g equivalence
  quotient-compatibility = compatibleEquivalence A g .snd

