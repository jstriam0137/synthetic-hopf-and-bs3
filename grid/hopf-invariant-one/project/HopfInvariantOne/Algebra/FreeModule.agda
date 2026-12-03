{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FreeModule where

-- A genuine free left module on any small type, built from the pinned
-- direct-sum HIT. Its universal linear extension and generatorwise
-- uniqueness are proved. This supplies constructive lifting machinery
-- for the exterior/bar free-resolution comparison.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Selection

module Maps (R : Ring ℓ-zero) where
  underlying : {M N : LeftModule R ℓ-zero} → LeftModuleHom M N
    → AbGroupHom (LeftModule→AbGroup M) (LeftModule→AbGroup N)
  underlying f = f .fst , makeIsGroupHom (IsLeftModuleHom.pres+ (f .snd))

  fromAdditive : {M N : LeftModule R ℓ-zero}
    (f : AbGroupHom (LeftModule→AbGroup M) (LeftModule→AbGroup N))
    → ((r : R .fst) (x : M .fst)
      → f .fst (LeftModuleStr._⋆_ (M .snd) r x) ≡ LeftModuleStr._⋆_ (N .snd) r (f .fst x))
    → LeftModuleHom M N
  fromAdditive f linear .fst = f .fst
  fromAdditive f linear .snd .IsLeftModuleHom.pres0 = IsGroupHom.pres1 (f .snd)
  fromAdditive f linear .snd .IsLeftModuleHom.pres+ = IsGroupHom.pres· (f .snd)
  fromAdditive f linear .snd .IsLeftModuleHom.pres- = IsGroupHom.presinv (f .snd)
  fromAdditive f linear .snd .IsLeftModuleHom.pres⋆ = linear

  zeroHom : (M N : LeftModule R ℓ-zero) → LeftModuleHom M N
  zeroHom M N = fromAdditive trivGroupHom
    (λ r x → sym (ModuleTheory.⋆AnnihilR R N r))

  addHom : (M N : LeftModule R ℓ-zero) → LeftModuleHom M N → LeftModuleHom M N → LeftModuleHom M N
  addHom M N f g = fromAdditive
    (addGroupHom (LeftModule→AbGroup M) (LeftModule→AbGroup N) (underlying f) (underlying g))
    (λ r x → cong₂ (LeftModuleStr._+_ (N .snd))
      (IsLeftModuleHom.pres⋆ (f .snd) r x) (IsLeftModuleHom.pres⋆ (g .snd) r x)
      ∙ sym (LeftModuleStr.⋆DistR+ (N .snd) r (f .fst x) (g .fst x)))

module Construction (R : Ring ℓ-zero) (I : Type₀) where
  private
    module Rs = RingStr (R .snd)
    module S = Selection.Construction I (λ _ → Ring→AbGroup R)
    module G = AbGroupStr (S.Total .snd)

  Group : AbGroup ℓ-zero
  Group = S.Total

  inclusion : (i : I) → AbGroupHom (Ring→AbGroup R) Group
  inclusion = S.basis

  scalar : (r : R .fst) → AbGroupHom Group Group
  scalar r = UP.⊕HIT→H-hom I (λ _ → R .fst) (λ _ → Ring→AbGroup R .snd) Group
    (λ i → (λ a → inclusion i .fst (Rs._·_ r a)) , makeIsGroupHom
      (λ a b → cong (inclusion i .fst) (Rs.·DistR+ r a b) ∙ sym (DS.base-add i (Rs._·_ r a) (Rs._·_ r b))))

  scalar-associative : (r s : R .fst) (x : Group .fst)
    → scalar (Rs._·_ r s) .fst x ≡ scalar r .fst (scalar s .fst x)
  scalar-associative r s = S.hom-agreement Group (scalar (Rs._·_ r s))
    (compGroupHom (scalar s) (scalar r))
    (λ i a → cong (inclusion i .fst) (sym (Rs.·Assoc r s a)))

  scalar-additive : (r s : R .fst) (x : Group .fst)
    → scalar (Rs._+_ r s) .fst x ≡ G._+_ (scalar r .fst x) (scalar s .fst x)
  scalar-additive r s = S.hom-agreement Group (scalar (Rs._+_ r s))
    (addGroupHom Group Group (scalar r) (scalar s))
    (λ i a → cong (inclusion i .fst) (Rs.·DistL+ r s a)
      ∙ sym (DS.base-add i (Rs._·_ r a) (Rs._·_ s a)))

  scalar-unit : (x : Group .fst) → scalar Rs.1r .fst x ≡ x
  scalar-unit = S.hom-agreement Group (scalar Rs.1r) idGroupHom
    (λ i a → cong (inclusion i .fst) (Rs.·IdL a))

  Free : LeftModule R ℓ-zero
  Free .fst = Group .fst
  Free .snd .LeftModuleStr.0m = G.0g
  Free .snd .LeftModuleStr._+_ = G._+_
  Free .snd .LeftModuleStr.-_ = G.-_
  Free .snd .LeftModuleStr._⋆_ r = scalar r .fst
  Free .snd .LeftModuleStr.isLeftModule .IsLeftModule.+IsAbGroup = G.isAbGroup
  Free .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆Assoc = scalar-associative
  Free .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistR+ r = IsGroupHom.pres· (scalar r .snd)
  Free .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistL+ = scalar-additive
  Free .snd .LeftModuleStr.isLeftModule .IsLeftModule.⋆IdL = scalar-unit

  generator : I → Free .fst
  generator i = inclusion i .fst Rs.1r

  scalar-generator : (i : I) (r : R .fst) → scalar r .fst (generator i) ≡ inclusion i .fst r
  scalar-generator i r = cong (inclusion i .fst) (Rs.·IdR r)

  module Extension (M : LeftModule R ℓ-zero) (f : I → M .fst) where
    private
      module Ms = LeftModuleStr (M .snd)
      Target = LeftModule→AbGroup M

      component : (i : I) → AbGroupHom (Ring→AbGroup R) Target
      component i = (λ r → r Ms.⋆ f i) , makeIsGroupHom (λ r s → Ms.⋆DistL+ r s (f i))

    additive : AbGroupHom Group Target
    additive = UP.⊕HIT→H-hom I (λ _ → R .fst) (λ _ → Ring→AbGroup R .snd) Target component

    scalar-compatible : (r : R .fst) (x : Free .fst)
      → additive .fst (scalar r .fst x) ≡ r Ms.⋆ additive .fst x
    scalar-compatible r = S.hom-agreement Target (compGroupHom (scalar r) additive)
      ((λ x → r Ms.⋆ additive .fst x) , makeIsGroupHom
        (λ x y → cong (Ms._⋆_ r) (IsGroupHom.pres· (additive .snd) x y)
          ∙ Ms.⋆DistR+ r (additive .fst x) (additive .fst y)))
      (λ i a → Ms.⋆Assoc r a (f i))

    linear : LeftModuleHom Free M
    linear = Maps.fromAdditive R additive scalar-compatible

    on-generator : (i : I) → linear .fst (generator i) ≡ f i
    on-generator i = Ms.⋆IdL (f i)

  extend : (M : LeftModule R ℓ-zero) → (I → M .fst) → LeftModuleHom Free M
  extend = Extension.linear

  extend-on-generator : (M : LeftModule R ℓ-zero) (f : I → M .fst) (i : I)
    → extend M f .fst (generator i) ≡ f i
  extend-on-generator = Extension.on-generator

  hom-agreement : (M : LeftModule R ℓ-zero) (f g : LeftModuleHom Free M)
    → ((i : I) → f .fst (generator i) ≡ g .fst (generator i))
    → (x : Free .fst) → f .fst x ≡ g .fst x
  hom-agreement M f g same = S.hom-agreement (LeftModule→AbGroup M)
    (Maps.underlying R f) (Maps.underlying R g)
    (λ i r → cong (f .fst) (sym (scalar-generator i r))
      ∙ IsLeftModuleHom.pres⋆ (f .snd) r (generator i)
      ∙ cong (LeftModuleStr._⋆_ (M .snd) r) (same i)
      ∙ sym (IsLeftModuleHom.pres⋆ (g .snd) r (generator i))
      ∙ cong (g .fst) (scalar-generator i r))
