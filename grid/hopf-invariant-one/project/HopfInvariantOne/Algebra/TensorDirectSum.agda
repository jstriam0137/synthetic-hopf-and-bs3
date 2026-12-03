{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TensorDirectSum where

-- The actual tensor-product HIT distributes over two actual direct sums.
-- Both maps, their values on basis tensors, and both inverse laws are
-- constructed. No chosen finite support or basis representation is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Selection

module Tensor {ℓ ℓ′} (A : AbGroup ℓ) (B : AbGroup ℓ′) where
  hom-agreement : ∀ {ℓ″} (C : AbGroup ℓ″)
    (f g : AbGroupHom (A ⨂ B) C)
    → ((a : A .fst) (b : B .fst)
      → f .fst (_⊗_ {AGr = A} {BGr = B} a b)
        ≡ g .fst (_⊗_ {AGr = A} {BGr = B} a b))
    → (x : (A ⨂ B) .fst) → f .fst x ≡ g .fst x
  hom-agreement C f g pure = ⊗elimProp
    (λ _ → AbGroupStr.is-set (C .snd) _ _) pure
    (λ x y px py → IsGroupHom.pres· (f .snd) x y
      ∙ cong₂ (AbGroupStr._+_ (C .snd)) px py
      ∙ sym (IsGroupHom.pres· (g .snd) x y))

module Construction (I J : Type₀)
  (A : I → AbGroup ℓ-zero) (B : J → AbGroup ℓ-zero) where
  private
    module L = Selection.Construction I A
    module R = Selection.Construction J B
    module D = Selection.Construction (I × J) (λ ij → A (ij .fst) ⨂ B (ij .snd))

  Source Target : AbGroup ℓ-zero
  Source = L.Total ⨂ R.Total
  Target = D.Total

  private
    module LG = AbGroupStr (L.Total .snd)
    module RG = AbGroupStr (R.Total .snd)
    module TG = AbGroupStr (Target .snd)

    component : (i : I) (a : A i .fst) → AbGroupHom R.Total Target
    component i a = UP.⊕HIT→H-hom J R.Carrier R.structure Target
      (λ j → compGroupHom (rIncl⨂ {G = A i} {H = B j} a) (D.basis (i , j)))

    Maps : AbGroup ℓ-zero
    Maps = HomGroup (AbGroup→Group R.Total) Target

    componentHom : (i : I) → AbGroupHom (A i) Maps
    componentHom i = component i , makeIsGroupHom (λ a b → GroupHom≡
      (funExt (R.hom-agreement Target
        (component i (AbGroupStr._+_ (A i .snd) a b))
        (addGroupHom R.Total Target (component i a) (component i b))
        (λ j c → cong (D.basis (i , j) .fst)
          (⊗DistL+⊗ {AGr = A i} {BGr = B j} a b c)
          ∙ IsGroupHom.pres· (D.basis (i , j) .snd) (a ⊗ c) (b ⊗ c)))))

    bilinear : AbGroupHom L.Total Maps
    bilinear = UP.⊕HIT→H-hom I L.Carrier L.structure Maps componentHom

  forward : AbGroupHom Source Target
  forward = ⨂→AbGroup-elim-hom Target
    (λ ab → bilinear .fst (ab .fst) .fst (ab .snd))
    (λ a b c → IsGroupHom.pres· (bilinear .fst a .snd) b c)
    (λ a b c → cong (λ f → f .fst c) (IsGroupHom.pres· (bilinear .snd) a b))
    (IsGroupHom.pres1 (bilinear .fst LG.0g .snd))

  backward : AbGroupHom Target Source
  backward = UP.⊕HIT→H-hom (I × J) D.Carrier D.structure Source
    (λ ij → inducedHom⨂ (L.basis (ij .fst)) (R.basis (ij .snd)))

  forward-basis : (i : I) (j : J) (a : A i .fst) (b : B j .fst)
    → forward .fst (L.basis i .fst a ⊗ R.basis j .fst b)
      ≡ D.basis (i , j) .fst (a ⊗ b)
  forward-basis i j a b = refl

  backward-basis : (i : I) (j : J) (a : A i .fst) (b : B j .fst)
    → backward .fst (D.basis (i , j) .fst (a ⊗ b))
      ≡ L.basis i .fst a ⊗ R.basis j .fst b
  backward-basis i j a b = refl

  forward-backward : (x : Target .fst) → forward .fst (backward .fst x) ≡ x
  forward-backward = D.hom-agreement Target (compGroupHom backward forward) idGroupHom
    (λ ij → Tensor.hom-agreement (A (ij .fst)) (B (ij .snd)) Target
      (compGroupHom (compGroupHom (D.basis ij) backward) forward) (D.basis ij)
      (λ a b → refl))

  private
    right-inverse-on-basis : (i : I) (a : A i .fst) (y : R.Total .fst)
      → backward .fst (forward .fst (L.basis i .fst a ⊗ y))
        ≡ L.basis i .fst a ⊗ y
    right-inverse-on-basis i a = R.hom-agreement Source
      (compGroupHom
        (compGroupHom (rIncl⨂ {G = L.Total} {H = R.Total} (L.basis i .fst a)) forward)
        backward)
      (rIncl⨂ {G = L.Total} {H = R.Total} (L.basis i .fst a))
      (λ j b → refl)

    right-inverse-on-tensor : (x : L.Total .fst) (y : R.Total .fst)
      → backward .fst (forward .fst (x ⊗ y)) ≡ x ⊗ y
    right-inverse-on-tensor x y = L.hom-agreement Source
      (compGroupHom
        (compGroupHom (lIncl⨂ {G = L.Total} {H = R.Total} y) forward) backward)
      (lIncl⨂ {G = L.Total} {H = R.Total} y)
      (λ i a → right-inverse-on-basis i a y) x

  backward-forward : (x : Source .fst) → backward .fst (forward .fst x) ≡ x
  backward-forward = Tensor.hom-agreement L.Total R.Total Source
    (compGroupHom forward backward) idGroupHom right-inverse-on-tensor

  equivalence : AbGroupEquiv Source Target
  equivalence .fst = isoToEquiv
    (iso (forward .fst) (backward .fst) forward-backward backward-forward)
  equivalence .snd = forward .snd
