{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TensorFreeBasis where

-- If an exponent-two group has a specified actual F₂ direct-sum
-- basis, its induced tensor module is the literal free R-module on
-- that basis. Both inverse linear maps and their basis formulas are
-- constructed for every characteristic-two ring.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Coeff
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.FreeResolutionHomotopy as Homotopy
import HopfInvariantOne.Algebra.TensorLeftModule as TM
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor

tensor-equivalence : (R : Ring ℓ-zero) (H K : AbGroup ℓ-zero) → AbGroupEquiv H K
  → LeftModuleEquiv (TM.Construction.Module R H) (TM.Construction.Module R K)
tensor-equivalence R H K e .fst = Tensor.Equivalence.equivalence
  {A = Ring→AbGroup R} {B = H} {C = Ring→AbGroup R} {D = K} idGroupEquiv e .fst
tensor-equivalence R H K e .snd = TM.Mapping.linear R H K (GroupEquiv→GroupHom e) .snd

module Construction (R : Ring ℓ-zero) (I : Type₀)
  (two-zero : RingStr._+_ (R .snd) (RingStr.1r (R .snd)) (RingStr.1r (R .snd)) ≡ RingStr.0r (R .snd)) where
  private
    module S = Selection.Construction I (λ _ → AC.Scalars)
    module F = FM.Construction R I
    module T = TM.Construction R S.Total
    module FS = LeftModuleStr (F.Free .snd)
    module Scalar = Coeff.Scalar F.Group
    module Char = Homotopy.CharacteristicTwo R two-zero

    basis-values : AbGroupHom S.Total F.Group
    basis-values = UP.⊕HIT→H-hom I S.Carrier S.structure F.Group
      (λ i → (λ b → Scalar.scale b (F.generator i)) , makeIsGroupHom
        (λ a b → Scalar.coefficient-linear (Char.double-zero F.Free) a b (F.generator i)))

  Source Target : LeftModule R ℓ-zero
  Source = T.Module
  Target = F.Free

  forward : LeftModuleHom Source Target
  forward = compLeftModuleHom (TM.Mapping.linear R S.Total F.Group basis-values) (TM.Counit.linear R F.Free)

  private
    backward-additive : AbGroupHom F.Group T.Group
    backward-additive = UP.⊕HIT→H-hom I (λ _ → R .fst) (λ _ → Ring→AbGroup R .snd) T.Group
      (λ i → lIncl⨂ {G = Ring→AbGroup R} {H = S.Total} (S.basis i .fst true))

    backward-scalar : (r : R .fst) (x : F.Free .fst)
      → backward-additive .fst (F.scalar r .fst x) ≡ T.scalar r .fst (backward-additive .fst x)
    backward-scalar r = Selection.Construction.hom-agreement I (λ _ → Ring→AbGroup R) T.Group
      (compGroupHom (F.scalar r) backward-additive) (compGroupHom backward-additive (T.scalar r))
      (λ i a → refl)

  backward : LeftModuleHom Target Source
  backward = FM.Maps.fromAdditive R backward-additive backward-scalar

  forward-basis : (r : R .fst) (i : I)
    → forward .fst (r ⊗ S.basis i .fst true) ≡ F.inclusion i .fst r
  forward-basis = λ r i → F.scalar-generator i r

  backward-basis : (i : I) (r : R .fst)
    → backward .fst (F.inclusion i .fst r) ≡ r ⊗ S.basis i .fst true
  backward-basis i r = refl

  forward-backward : (x : Target .fst) → forward .fst (backward .fst x) ≡ x
  forward-backward = F.hom-agreement F.Free (compLeftModuleHom backward forward) (idLeftModuleHom F.Free)
    (λ i → F.scalar-unit (F.generator i))

  private
    pure-basis : (r : R .fst) (i : I) (b : Bool)
      → backward .fst (forward .fst (r ⊗ S.basis i .fst b)) ≡ r ⊗ S.basis i .fst b
    pure-basis r i true = cong (backward .fst) (F.scalar-generator i r)
    pure-basis r i false = cong (backward .fst) (ModuleTheory.⋆AnnihilR R F.Free r)
      ∙ IsLeftModuleHom.pres0 (backward .snd)
      ∙ sym (cong (λ y → _⊗_ {AGr = Ring→AbGroup R} {BGr = S.Total} r y) (DS.base-neutral i)
        ∙ ⊗AnnihilR {AGr = Ring→AbGroup R} {BGr = S.Total} r)

    pure : (r : R .fst) (x : S.Total .fst)
      → backward .fst (forward .fst (r ⊗ x)) ≡ r ⊗ x
    pure r = S.hom-agreement T.Group
      (compGroupHom (rIncl⨂ {G = Ring→AbGroup R} {H = S.Total} r)
        (FM.Maps.underlying R {M = Source} {N = Source} (compLeftModuleHom forward backward)))
      (rIncl⨂ {G = Ring→AbGroup R} {H = S.Total} r) (pure-basis r)

  backward-forward : (x : Source .fst) → backward .fst (forward .fst x) ≡ x
  backward-forward = Tensor.hom-ext
    (FM.Maps.underlying R {M = Source} {N = Source} (compLeftModuleHom forward backward)) idGroupHom pure

  equivalence : LeftModuleEquiv Source Target
  equivalence .fst = isoToEquiv (iso (forward .fst) (backward .fst) forward-backward backward-forward)
  equivalence .snd = forward .snd
