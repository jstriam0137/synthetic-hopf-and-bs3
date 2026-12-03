{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TensorLeftModule where

-- The actual additive tensor R⊗H is a genuine left R-module. The
-- actual induction/restriction unit and counit, their naturality, and
-- the counit computation are constructed from the pinned tensor HIT.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor

module Construction (R : Ring ℓ-zero) (H : AbGroup ℓ-zero) where
  private
    module RS = RingStr (R .snd)
    RG = Ring→AbGroup R

  Group : AbGroup ℓ-zero
  Group = RG ⨂ H
  private module G = AbGroupStr (Group .snd)

  scalar : (r : R .fst) → AbGroupHom Group Group
  scalar r = inducedHom⨂
    ((λ a → RS._·_ r a) , makeIsGroupHom (RS.·DistR+ r)) idGroupHom

  scalar-associative : (r s : R .fst) (x : Group .fst)
    → scalar (RS._·_ r s) .fst x ≡ scalar r .fst (scalar s .fst x)
  scalar-associative r s = Tensor.hom-ext (scalar (RS._·_ r s))
    (compGroupHom (scalar s) (scalar r))
    (λ a h → cong (λ z → _⊗_ {AGr = RG} {BGr = H} z h) (sym (RS.·Assoc r s a)))

  scalar-additive : (r s : R .fst) (x : Group .fst)
    → scalar (RS._+_ r s) .fst x ≡ G._+_ (scalar r .fst x) (scalar s .fst x)
  scalar-additive r s = Tensor.hom-ext (scalar (RS._+_ r s))
    (addGroupHom Group Group (scalar r) (scalar s))
    (λ a h → cong (λ z → _⊗_ {AGr = RG} {BGr = H} z h) (RS.·DistL+ r s a)
      ∙ ⊗DistL+⊗ (RS._·_ r a) (RS._·_ s a) h)

  scalar-unit : (x : Group .fst) → scalar RS.1r .fst x ≡ x
  scalar-unit = Tensor.hom-ext (scalar RS.1r) idGroupHom
    (λ a h → cong (λ z → _⊗_ {AGr = RG} {BGr = H} z h) (RS.·IdL a))

  Module : LeftModule R ℓ-zero
  Module .fst = Group .fst
  Module .snd .LeftModuleStr.0m = G.0g
  Module .snd .LeftModuleStr._+_ = G._+_
  Module .snd .LeftModuleStr.-_ = G.-_
  Module .snd .LeftModuleStr._⋆_ r = scalar r .fst
  Module .snd .LeftModuleStr.isLeftModule .IsLeftModule.+IsAbGroup = G.isAbGroup
  Module .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆Assoc = scalar-associative
  Module .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistR+ r = IsGroupHom.pres· (scalar r .snd)
  Module .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistL+ = scalar-additive
  Module .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆IdL = scalar-unit

  unit : AbGroupHom H Group
  unit = rIncl⨂ {G = RG} {H = H} RS.1r

module Mapping (R : Ring ℓ-zero) (H K : AbGroup ℓ-zero) (f : AbGroupHom H K) where
  private
    module S = Construction R H
    module T = Construction R K

  additive : AbGroupHom S.Group T.Group
  additive = inducedHom⨂ idGroupHom f

  scalar-compatible : (r : R .fst) (x : S.Module .fst)
    → additive .fst (S.scalar r .fst x) ≡ T.scalar r .fst (additive .fst x)
  scalar-compatible r = Tensor.hom-ext
    (compGroupHom (S.scalar r) additive) (compGroupHom additive (T.scalar r))
    (λ a h → refl)

  linear : LeftModuleHom S.Module T.Module
  linear = FM.Maps.fromAdditive R additive scalar-compatible

  unit-natural : (h : H .fst) → additive .fst (S.unit .fst h) ≡ T.unit .fst (f .fst h)
  unit-natural h = refl

module Counit (R : Ring ℓ-zero) (M : LeftModule R ℓ-zero) where
  private
    H = LeftModule→AbGroup M
    module S = Construction R H
    module MS = LeftModuleStr (M .snd)
    module MT = ModuleTheory R M

  additive : AbGroupHom S.Group H
  additive = ⨂→AbGroup-elim-hom H (λ rx → MS._⋆_ (rx .fst) (rx .snd))
    MS.⋆DistR+ MS.⋆DistL+ (MT.⋆AnnihilR (RingStr.0r (R .snd)))

  scalar-compatible : (r : R .fst) (x : S.Module .fst)
    → additive .fst (S.scalar r .fst x) ≡ MS._⋆_ r (additive .fst x)
  scalar-compatible r = Tensor.hom-ext
    (compGroupHom (S.scalar r) additive)
    ((λ x → MS._⋆_ r (additive .fst x)) , makeIsGroupHom
      (λ x y → cong (MS._⋆_ r) (IsGroupHom.pres· (additive .snd) x y)
        ∙ MS.⋆DistR+ r (additive .fst x) (additive .fst y)))
    (λ a x → MS.⋆Assoc r a x)

  linear : LeftModuleHom S.Module M
  linear = FM.Maps.fromAdditive R additive scalar-compatible

  unit-counit : (x : M .fst) → additive .fst (S.unit .fst x) ≡ x
  unit-counit = MS.⋆IdL

module Naturality (R : Ring ℓ-zero) (M N : LeftModule R ℓ-zero) (f : LeftModuleHom M N) where
  private
    module CM = Counit R M
    module CN = Counit R N
    module F = Mapping R (LeftModule→AbGroup M) (LeftModule→AbGroup N) (FM.Maps.underlying R f)

  counit-natural : (x : Construction.Module R (LeftModule→AbGroup M) .fst)
    → CN.linear .fst (F.linear .fst x) ≡ f .fst (CM.linear .fst x)
  counit-natural = Tensor.hom-ext
    (compGroupHom F.additive CN.additive) (compGroupHom CM.additive (FM.Maps.underlying R f))
    (λ a x → sym (IsLeftModuleHom.pres⋆ (f .snd) a x))
