{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ModuleEquivalences where

-- Explicit forward and inverse linear maps for actual module
-- equivalences. The inverse scalar law follows from the two genuine
-- inverse paths and the forward scalar law, without transport tricks.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.FreeModule as FM

module Construction (R : Ring ℓ-zero) (M N : LeftModule R ℓ-zero) (e : LeftModuleEquiv M N) where
  forward : LeftModuleHom M N
  forward = e .fst .fst , e .snd

  additive-equivalence : AbGroupEquiv (LeftModule→AbGroup M) (LeftModule→AbGroup N)
  additive-equivalence .fst = e .fst
  additive-equivalence .snd = FM.Maps.underlying R forward .snd

  private
    inverse-additive : AbGroupHom (LeftModule→AbGroup N) (LeftModule→AbGroup M)
    inverse-additive = GroupEquiv→GroupHom (invGroupEquiv additive-equivalence)

    inverse-scalar : (r : R .fst) (y : N .fst)
      → inverse-additive .fst (LeftModuleStr._⋆_ (N .snd) r y)
        ≡ LeftModuleStr._⋆_ (M .snd) r (inverse-additive .fst y)
    inverse-scalar r y = cong (inverse-additive .fst)
      (cong (LeftModuleStr._⋆_ (N .snd) r) (sym (secEq (e .fst) y)))
      ∙ cong (inverse-additive .fst) (sym (IsLeftModuleHom.pres⋆ (forward .snd) r (inverse-additive .fst y)))
      ∙ retEq (e .fst) (LeftModuleStr._⋆_ (M .snd) r (inverse-additive .fst y))

  backward : LeftModuleHom N M
  backward = FM.Maps.fromAdditive R inverse-additive inverse-scalar

  inverse : LeftModuleEquiv N M
  inverse .fst = invEquiv (e .fst)
  inverse .snd = backward .snd

compose : (R : Ring ℓ-zero) {M N P : LeftModule R ℓ-zero}
  → LeftModuleEquiv M N → LeftModuleEquiv N P → LeftModuleEquiv M P
compose R e f .fst = compEquiv (e .fst) (f .fst)
compose R e f .snd = compLeftModuleHom (e .fst .fst , e .snd) (f .fst .fst , f .snd) .snd
