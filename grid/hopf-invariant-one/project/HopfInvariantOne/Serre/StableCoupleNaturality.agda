{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.StableCoupleNaturality where

-- Morphisms preserve the three arrows at their literal coefficient,
-- Whitehead and positive homotopy indices; the differential follows.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom)
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
import HopfInvariantOne.Serre.StableExactCouple as Stable

record Morphism {r : ℕ} {ℓ : Level} (C D : Couple r ℓ) : Type (ℓ-suc ℓ) where
  private module S = Couple C
  private module T = Couple D
  field
    absolute : ∀ N q t → AbGroupHom (S.Absolute N q t) (T.Absolute N q t)
    layer : ∀ N q t → AbGroupHom (S.Layer N q t) (T.Layer N q t)
    step-square : ∀ N q t x → absolute N q t .fst (S.step N q t .fst x)
      ≡ T.step N q t .fst (absolute N (suc q) t .fst x)
    connecting-square : ∀ N q t x → layer N q t .fst (S.connecting N q t .fst x)
      ≡ T.connecting N q t .fst (absolute N q t .fst x)
    inclusion-square : ∀ N q t x → absolute (suc N) (advance r q) t .fst (S.inclusion N q t .fst x)
      ≡ T.inclusion N q t .fst (layer N q t .fst x)

module Laws {r : ℕ} {ℓ} {C D : Couple r ℓ} (m : Morphism C D) where
  open Morphism m
  private module S = Stable.Construction C
  private module T = Stable.Construction D

  differential-square : ∀ N q t x → layer (suc N) (advance r q) t .fst (S.differential N q t .fst x)
    ≡ T.differential N q t .fst (layer N q t .fst x)
  differential-square N q t x = connecting-square (suc N) (advance r q) t _
    ∙ cong (Couple.connecting D (suc N) (advance r q) t .fst) (inclusion-square N q t x)

identity : ∀ {r ℓ} (C : Couple r ℓ) → Morphism C C
identity C .Morphism.absolute _ _ _ = idGroupHom
identity C .Morphism.layer _ _ _ = idGroupHom
identity C .Morphism.step-square _ _ _ x = refl
identity C .Morphism.connecting-square _ _ _ x = refl
identity C .Morphism.inclusion-square _ _ _ x = refl
