{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.LinearHomGroup where

-- Actual left-module homomorphisms form an abelian group under
-- pointwise operations. Evaluation on the generators of the genuine
-- free-module HIT is an abelian-group equivalence with all families
-- of target values. Composition is additive in either variable.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (negGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.FreeModule as FM

module Construction (R : Ring ℓ-zero) (M N : LeftModule R ℓ-zero) where
  private
    module Ns = LeftModuleStr (N .snd)
    module Maps = FM.Maps R

  laws-prop : (f : M .fst → N .fst) → isProp (IsLeftModuleHom (M .snd) f (N .snd))
  laws-prop f p q i .IsLeftModuleHom.pres0 = Ns.is-set _ _ (p .IsLeftModuleHom.pres0) (q .IsLeftModuleHom.pres0) i
  laws-prop f p q i .IsLeftModuleHom.pres+ x y = Ns.is-set _ _ (p .IsLeftModuleHom.pres+ x y) (q .IsLeftModuleHom.pres+ x y) i
  laws-prop f p q i .IsLeftModuleHom.pres- x = Ns.is-set _ _ (p .IsLeftModuleHom.pres- x) (q .IsLeftModuleHom.pres- x) i
  laws-prop f p q i .IsLeftModuleHom.pres⋆ r x = Ns.is-set _ _ (p .IsLeftModuleHom.pres⋆ r x) (q .IsLeftModuleHom.pres⋆ r x) i

  hom-path : {f g : LeftModuleHom M N} → f .fst ≡ g .fst → f ≡ g
  hom-path = Σ≡Prop laws-prop

  hom-set : isSet (LeftModuleHom M N)
  hom-set = isSetΣSndProp (isSetΠ (λ _ → Ns.is-set)) laws-prop

  private
    scalar-hom : (r : R .fst) → AbGroupHom (LeftModule→AbGroup N) (LeftModule→AbGroup N)
    scalar-hom r = Ns._⋆_ r , makeIsGroupHom (Ns.⋆DistR+ r)

  negate : LeftModuleHom M N → LeftModuleHom M N
  negate f = Maps.fromAdditive
    (negGroupHom (LeftModule→AbGroup M) (LeftModule→AbGroup N) (Maps.underlying f))
    (λ r x → cong Ns.-_ (IsLeftModuleHom.pres⋆ (f .snd) r x)
      ∙ sym (IsGroupHom.presinv (scalar-hom r .snd) (f .fst x)))

  Group : AbGroup ℓ-zero
  Group = makeAbGroup (Maps.zeroHom M N) (Maps.addHom M N) negate hom-set
    (λ f g h → hom-path (funExt λ x → Ns.+Assoc (f .fst x) (g .fst x) (h .fst x)))
    (λ f → hom-path (funExt λ x → Ns.+IdR (f .fst x)))
    (λ f → hom-path (funExt λ x → Ns.+InvR (f .fst x)))
    (λ f g → hom-path (funExt λ x → Ns.+Comm (f .fst x) (g .fst x)))

Hom : (R : Ring ℓ-zero) → LeftModule R ℓ-zero → LeftModule R ℓ-zero → AbGroup ℓ-zero
Hom = Construction.Group

precompose : (R : Ring ℓ-zero) (A B C : LeftModule R ℓ-zero)
  → LeftModuleHom A B → AbGroupHom (Hom R B C) (Hom R A C)
precompose R A B C f = (λ g → compLeftModuleHom f g) , makeIsGroupHom
  (λ g h → Construction.hom-path R A C refl)

postcompose : (R : Ring ℓ-zero) (A B C : LeftModule R ℓ-zero)
  → LeftModuleHom B C → AbGroupHom (Hom R A B) (Hom R A C)
postcompose R A B C g = (λ f → compLeftModuleHom f g) , makeIsGroupHom
  (λ f h → Construction.hom-path R A C (funExt λ x → IsLeftModuleHom.pres+ (g .snd) (f .fst x) (h .fst x)))

module FreeEvaluation (R : Ring ℓ-zero) (I : Type₀) (M : LeftModule R ℓ-zero) where
  private module F = FM.Construction R I

  Values : AbGroup ℓ-zero
  Values = ΠAbGroup {X = I} (λ _ → LeftModule→AbGroup M)

  evaluation : AbGroupHom (Hom R F.Free M) Values
  evaluation .fst f i = f .fst (F.generator i)
  evaluation .snd = makeIsGroupHom (λ f g → refl)

  evaluation-extension : (values : I → M .fst) → evaluation .fst (F.extend M values) ≡ values
  evaluation-extension values = funExt (F.extend-on-generator M values)

  extension-evaluation : (f : LeftModuleHom F.Free M) → F.extend M (evaluation .fst f) ≡ f
  extension-evaluation f = Construction.hom-path R F.Free M
    (funExt (F.hom-agreement M (F.extend M (evaluation .fst f)) f
      (F.extend-on-generator M (evaluation .fst f))))

  equivalence : AbGroupEquiv (Hom R F.Free M) Values
  equivalence .fst = isoToEquiv (iso (evaluation .fst) (F.extend M) evaluation-extension extension-evaluation)
  equivalence .snd = evaluation .snd
