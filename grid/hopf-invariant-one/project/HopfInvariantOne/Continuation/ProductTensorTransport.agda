{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductTensorTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; inducedHom⨂)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor

pure-left : (X : ℕ → AbGroup ℓ-zero) (Y : AbGroup ℓ-zero) {l m : ℕ}
  (α : l ≡ m) (x : X l .fst) (y : Y .fst)
  → subst (λ d → (X d ⨂ Y) .fst) α (x ⊗ y)
    ≡ _⊗_ {AGr = X m} {BGr = Y} (subst (λ d → X d .fst) α x) y
pure-left X Y {l} α x y = J
  (λ m α → subst (λ d → (X d ⨂ Y) .fst) α (x ⊗ y)
      ≡ _⊗_ {AGr = X m} {BGr = Y} (subst (λ d → X d .fst) α x) y)
  (substRefl {B = λ d → (X d ⨂ Y) .fst} {x = l} (x ⊗ y)
   ∙ cong (λ z → _⊗_ {AGr = X l} {BGr = Y} z y) (sym (substRefl {B = λ d → X d .fst} {x = l} x))) α

module At (X Y Z : ℕ → AbGroup ℓ-zero) (π : (t : ℕ) → AbGroupHom (Y t) (Z t)) where
  private
    Input Output : ℕ → ℕ → Type₀
    Input l r = (X l ⨂ Y r) .fst
    Output l r = (X l ⨂ Z r) .fst
    read : (l r : ℕ) → AbGroupHom (X l ⨂ Y r) (X l ⨂ Z r)
    read l r = inducedHom⨂ idGroupHom (π r)
    change : (l : ℕ) {s t : ℕ} → s ≡ t → AbGroupHom (X l ⨂ Y s) (X l ⨂ Z t)
    change l {t = t} β = inducedHom⨂ idGroupHom (compGroupHom (Grade.At.hom Y β) (π t))

  slide : {l m s t : ℕ} (α : l ≡ m) (β : s ≡ t) (w : Input l s)
    → read m t .fst (subst (Input m) β (subst (λ d → Input d s) α w))
      ≡ subst (λ d → Output d t) α (change l β .fst w)
  slide {l} {s = s} α β = J (λ m α → {t : ℕ} (β : s ≡ t) (w : Input l s)
    → read m t .fst (subst (Input m) β (subst (λ d → Input d s) α w))
      ≡ subst (λ d → Output d t) α (change l β .fst w))
    (J (λ t β → (w : Input l s) → read l t .fst (subst (Input l) β (subst (λ d → Input d s) refl w))
      ≡ subst (λ d → Output d t) refl (change l β .fst w))
      (λ w → cong (read l s .fst) (substRefl {B = Input l} {x = s} _
                                    ∙ substRefl {B = λ d → Input d s} {x = l} w)
        ∙ Tensor.hom-ext (read l s) (change l refl)
            (λ x y → cong (_⊗_ {AGr = X l} {BGr = Z s} x)
                           (cong (π s .fst) (sym (substRefl {B = λ d → Y d .fst} {x = s} y)))) w
        ∙ sym (substRefl {B = λ d → Output d s} {x = l} _))) α β
