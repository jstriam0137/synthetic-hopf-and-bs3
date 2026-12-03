{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.MappingTowerLoops where

-- Increasing the coefficient degree and the Whitehead index by one
-- deloops the actual fiberwise section tower.  The equivalences commute
-- with the literal tower maps and projections as pointed maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Serre.MappingLoops as MappingLoops
import HopfInvariantOne.Serre.MappingTower as Mapping
import HopfInvariantOne.Serre.WhiteheadTower as Whitehead
import HopfInvariantOne.Serre.WhiteheadFunctor as Functor
import HopfInvariantOne.Serre.WhiteheadLoops as WhiteheadLoops

private
  abstract
    paste-square : {ℓ : Level} {A₀ A₁ B₀ B₁ C₀ C₁ : Pointed ℓ}
      (a : A₁ →∙ A₀) (b : B₁ →∙ B₀) (c : C₁ →∙ C₀)
      (u₁ : B₁ →∙ A₁) (u₀ : B₀ →∙ A₀)
      (v₁ : C₁ →∙ B₁) (v₀ : C₀ →∙ B₀)
      → a ∘∙ u₁ ≡ u₀ ∘∙ b → b ∘∙ v₁ ≡ v₀ ∘∙ c
      → a ∘∙ (u₁ ∘∙ v₁) ≡ (u₀ ∘∙ v₀) ∘∙ c
    paste-square a b c u₁ u₀ v₁ v₀ p q =
      sym (∘∙-assoc a u₁ v₁) ∙ cong (_∘∙ v₁) p
      ∙ ∘∙-assoc u₀ b v₁ ∙ cong (u₀ ∘∙_) q
      ∙ sym (∘∙-assoc u₀ v₀ c)

module DeloopCover {ℓ : Level} (A B : Pointed ℓ) (mapping-delooping : A ≃∙ Ω B) where

  module S = Whitehead.Construction A
  module T = Whitehead.Construction B
  module L = Whitehead.Construction (Ω B)
  module E = Functor.Equivalences mapping-delooping
  module C = Functor.Maps A (Ω B)
  module W (q : ℕ) = WhiteheadLoops.Construction B q
  module WT = WhiteheadLoops.Tower B

  abstract
    cover-delooping : (q : ℕ) → S.Cover q ≃∙ Ω (T.Cover (suc q))
    cover-delooping q = compEquiv∙ (E.cover-equivalence q) (W.cover-loop-equivalence q)
  
    projection-square : (q : ℕ)
      → Ω→ (T.projection (suc q)) ∘∙ ≃∙map (cover-delooping q)
        ≡ ≃∙map mapping-delooping ∘∙ S.projection q
    projection-square q =
      sym (∘∙-assoc (Ω→ (T.projection (suc q)))
        (≃∙map (W.cover-loop-equivalence q)) (E.forward q))
      ∙ cong (_∘∙ E.forward q) (W.projection-square q)
      ∙ C.projection-square q (≃∙map mapping-delooping)
  
    step-square : (q : ℕ)
      → Ω→ (T.step (suc q)) ∘∙ ≃∙map (cover-delooping (suc q))
        ≡ ≃∙map (cover-delooping q) ∘∙ S.step q
    step-square q = paste-square
      {A₀ = Ω (T.Cover (suc q))} {A₁ = Ω (T.Cover (suc (suc q)))}
      {B₀ = L.Cover q} {B₁ = L.Cover (suc q)}
      {C₀ = S.Cover q} {C₁ = S.Cover (suc q)}
      (Ω→ (T.step (suc q))) (L.step q) (S.step q)
      (≃∙map (W.cover-loop-equivalence (suc q))) (≃∙map (W.cover-loop-equivalence q))
      (E.forward (suc q)) (E.forward q)
      (WT.step-square q) (C.step-square q (≃∙map mapping-delooping))

module Pointwise {ℓF ℓG : Level} (F : Type ℓF) (G : AbGroup ℓG) (N : ℕ) where
  module M = MappingLoops.Construction F G

  abstract
    mapping-delooping : M.Mapping N ≃∙ Ω (M.Mapping (suc N))
    mapping-delooping = invEquiv∙ (M.loop-equivalence N)

    -- Public computation for the deliberately opaque equivalence. The
    -- inverse of MappingLoops.loop-iso is the literal pointwise EM
    -- delooping, and this theorem retains that normalization.
    mapping-delooping-function : mapping-delooping .fst .fst ≡ Iso.inv (M.loop-iso N)
    mapping-delooping-function = refl

  module Covers = DeloopCover (M.Mapping N) (M.Mapping (suc N)) mapping-delooping
  open Covers public

module Construction {ℓB ℓF ℓG : Level} (B : Type ℓB)
  (F : B → Type ℓF) (G : AbGroup ℓG) (N : ℕ) where

  module S = Mapping.Construction B F G N
  module T = Mapping.Construction B F G (suc N)
  module P (b : B) = Pointwise (F b) G N

  private
    sections-loops-iso : {ℓ : Level} (A : B → Pointed ℓ)
      → Iso ((b : B) → typ (Ω (A b))) (typ (Ω (Πᵘ∙ B A)))
    sections-loops-iso A .Iso.fun p i b = p b i
    sections-loops-iso A .Iso.inv p b i = p i b
    sections-loops-iso A .Iso.sec p = refl
    sections-loops-iso A .Iso.ret p = refl

  stage-delooping : (q : ℕ) → S.Stage q ≃∙ Ω (T.Stage (suc q))
  stage-delooping q .fst = compEquiv
    (equivΠCod λ b → P.cover-delooping b q .fst)
    (isoToEquiv (sections-loops-iso (λ b → P.T.Cover b (suc q))))
  stage-delooping q .snd i j b = P.cover-delooping b q .snd i j

  sections-delooping : S.Tower.Sections ≃∙ Ω T.Tower.Sections
  sections-delooping .fst = compEquiv
    (equivΠCod λ b → P.mapping-delooping b .fst)
    (isoToEquiv (sections-loops-iso T.FiberMapping))
  sections-delooping .snd i j b = P.mapping-delooping b .snd i j

  step-square : (q : ℕ)
    → Ω→ (T.step (suc q)) ∘∙ ≃∙map (stage-delooping (suc q))
      ≡ ≃∙map (stage-delooping q) ∘∙ S.step q
  step-square q = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ s → λ k i b → P.step-square b q k .fst (s b) i)

  projection-square : (q : ℕ)
    → Ω→ (T.projection (suc q)) ∘∙ ≃∙map (stage-delooping q)
      ≡ ≃∙map sections-delooping ∘∙ S.projection q
  projection-square q = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ s → λ k i b → P.projection-square b q k .fst (s b) i)
