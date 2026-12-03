{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorCoefficientTensor where

-- The actual one-generator exterior coefficient group tensored with
-- any exponent-two group is its direct square. The three coefficient
-- operators in the repeated-u contraction have their literal coordinate
-- formulas, and the equivalence is natural in the other tensor factor.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.ExteriorOneResolution as One
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor

module Scalar {ℓ} (H : AbGroup ℓ) where
  private module G = AbGroupStr (H .snd)

  scale : Bool → H .fst → H .fst
  scale false x = G.0g
  scale true x = x

  linear : (b : Bool) (x y : H .fst)
    → scale b (G._+_ x y) ≡ G._+_ (scale b x) (scale b y)
  linear false x y = sym (G.+IdL G.0g)
  linear true x y = refl

  coefficient-linear : ((x : H .fst) → G._+_ x x ≡ G.0g)
    → (a b : Bool) (x : H .fst)
    → scale (AbGroupStr._+_ (One.Coefficients.Scalars .snd) a b) x
      ≡ G._+_ (scale a x) (scale b x)
  coefficient-linear double-zero false false x = sym (G.+IdL G.0g)
  coefficient-linear double-zero false true x = sym (G.+IdL x)
  coefficient-linear double-zero true false x = sym (G.+IdR x)
  coefficient-linear double-zero true true x = sym (double-zero x)

scalar-natural : ∀ {ℓ ℓ′} {H : AbGroup ℓ} {K : AbGroup ℓ′}
  (f : AbGroupHom H K) (b : Bool) (x : H .fst)
  → f .fst (Scalar.scale H b x) ≡ Scalar.scale K b (f .fst x)
scalar-natural f false x = IsGroupHom.pres1 (f .snd)
scalar-natural f true x = refl

module Construction {ℓ} (H : AbGroup ℓ)
  (double-zero : (x : H .fst) → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd)) where
  private
    module C = One.Coefficients
    module G = AbGroupStr (H .snd)
  open Scalar H

  Source Target : AbGroup ℓ
  Source = C.A ⨂ H
  Target = AbDirProd H H

  forward : AbGroupHom Source Target
  forward = ⨂→AbGroup-elim-hom Target
    (λ ah → scale (ah .fst .fst) (ah .snd) , scale (ah .fst .snd) (ah .snd))
    (λ a x y → ΣPathP (linear (a .fst) x y , linear (a .snd) x y))
    (λ a b x → ΣPathP
      (coefficient-linear double-zero (a .fst) (b .fst) x ,
       coefficient-linear double-zero (a .snd) (b .snd) x))
    refl

  private
    constant-coefficient : C.A .fst
    constant-coefficient = true , false
    linear-coefficient : C.A .fst
    linear-coefficient = false , true

    left right : AbGroupHom Target Source
    left = (λ xy → constant-coefficient ⊗ xy .fst) , makeIsGroupHom
      (λ xy zw → ⊗DistR+⊗ constant-coefficient (xy .fst) (zw .fst))
    right = (λ xy → linear-coefficient ⊗ xy .snd) , makeIsGroupHom
      (λ xy zw → ⊗DistR+⊗ linear-coefficient (xy .snd) (zw .snd))

  backward : AbGroupHom Target Source
  backward = addGroupHom Target Source left right

  forward-backward : (x : Target .fst) → forward .fst (backward .fst x) ≡ x
  forward-backward (x , y) = ΣPathP (G.+IdR x , G.+IdL y)

  private
    pure-inverse : (a : C.A .fst) (x : H .fst)
      → backward .fst (forward .fst (a ⊗ x)) ≡ a ⊗ x
    pure-inverse (false , false) x =
      cong₂ _+⊗_ (⊗AnnihilR constant-coefficient) (⊗AnnihilR linear-coefficient)
      ∙ +⊗IdL 0⊗ ∙ sym (⊗AnnihilL x)
    pure-inverse (false , true) x =
      cong (_+⊗ (linear-coefficient ⊗ x)) (⊗AnnihilR constant-coefficient)
      ∙ +⊗IdL (linear-coefficient ⊗ x)
    pure-inverse (true , false) x =
      cong ((constant-coefficient ⊗ x) +⊗_) (⊗AnnihilR linear-coefficient)
      ∙ +⊗IdR (constant-coefficient ⊗ x)
    pure-inverse (true , true) x = sym (⊗DistL+⊗ constant-coefficient linear-coefficient x)

  backward-forward : (x : Source .fst) → backward .fst (forward .fst x) ≡ x
  backward-forward = Tensor.hom-ext (compGroupHom forward backward) idGroupHom pure-inverse

  equivalence : AbGroupEquiv Source Target
  equivalence .fst = isoToEquiv
    (iso (forward .fst) (backward .fst) forward-backward backward-forward)
  equivalence .snd = forward .snd

  shift retract project : AbGroupHom Target Target
  shift = (λ x → G.0g , x .fst) , makeIsGroupHom
    (λ x y → ΣPathP (sym (G.+IdL G.0g) , refl))
  retract = (λ x → x .snd , G.0g) , makeIsGroupHom
    (λ x y → ΣPathP (refl , sym (G.+IdL G.0g)))
  project = (λ x → x .fst , G.0g) , makeIsGroupHom
    (λ x y → ΣPathP (refl , sym (G.+IdL G.0g)))

  differential-coordinates : (x : Source .fst)
    → forward .fst (inducedHom⨂ C.differential idGroupHom .fst x)
      ≡ shift .fst (forward .fst x)
  differential-coordinates = Tensor.hom-ext
    (compGroupHom (inducedHom⨂ C.differential idGroupHom) forward)
    (compGroupHom forward shift) (λ a x → refl)

  homotopy-coordinates : (x : Source .fst)
    → forward .fst (inducedHom⨂ C.homotopy idGroupHom .fst x)
      ≡ retract .fst (forward .fst x)
  homotopy-coordinates = Tensor.hom-ext
    (compGroupHom (inducedHom⨂ C.homotopy idGroupHom) forward)
    (compGroupHom forward retract) (λ a x → refl)

  projection-coordinates : (x : Source .fst)
    → forward .fst (inducedHom⨂ C.projection idGroupHom .fst x)
      ≡ project .fst (forward .fst x)
  projection-coordinates = Tensor.hom-ext
    (compGroupHom (inducedHom⨂ C.projection idGroupHom) forward)
    (compGroupHom forward project) (λ a x → refl)

module Naturality {ℓ ℓ′} (H : AbGroup ℓ) (K : AbGroup ℓ′)
  (double-H : (x : H .fst) → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd))
  (double-K : (x : K .fst) → AbGroupStr._+_ (K .snd) x x ≡ AbGroupStr.0g (K .snd))
  (f : AbGroupHom H K) where
  private
    module From = Construction H double-H
    module To = Construction K double-K

  coordinates : AbGroupHom From.Target To.Target
  coordinates = (λ x → f .fst (x .fst) , f .fst (x .snd)) , makeIsGroupHom
    (λ x y → ΣPathP
      (IsGroupHom.pres· (f .snd) (x .fst) (y .fst) ,
       IsGroupHom.pres· (f .snd) (x .snd) (y .snd)))

  natural : (x : From.Source .fst)
    → To.forward .fst (inducedHom⨂ idGroupHom f .fst x)
      ≡ coordinates .fst (From.forward .fst x)
  natural = Tensor.hom-ext
    (compGroupHom (inducedHom⨂ idGroupHom f) To.forward)
    (compGroupHom From.forward coordinates)
    (λ a x → ΣPathP
      (sym (scalar-natural f (a .fst) x) , sym (scalar-natural f (a .snd) x)))
