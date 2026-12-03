{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.TowerSecondaryWindow where

-- A genuine geometric instance of the finite secondary-differential
-- construction.  The input is only six pointed spaces and five maps.
-- The required exactness witnesses are supplied by their actual fiber
-- long exact sequences, not by assumptions about an abstract complex.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.HomotopyLES
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.ExactCouple.FiniteWindow as W

private
  variable
    ℓ : Level

record TowerSix (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    X₀ X₁ X₂ X₃ X₄ X₅ : Pointed ℓ
    i₀ : X₁ →∙ X₀
    i₁ : X₂ →∙ X₁
    i₂ : X₃ →∙ X₂
    i₃ : X₄ →∙ X₃
    i₄ : X₅ →∙ X₄

module Window (tower : TowerSix ℓ) (n : ℕ) where
  open TowerSix tower
  private
    module L₀ = FiberLES i₀
    module L₁ = FiberLES i₁
    module L₂ = FiberLES i₂
    module L₃ = FiberLES i₃
    module L₄ = FiberLES i₄

  -- Put k = 4+n.  Source E uses π_k fiber(i₁), and target E uses
  -- π_(k-1) fiber(i₃).  The incoming/outgoing terms have the precise
  -- adjacent degree shifts.  The smallest group is π_(k-2), hence all
  -- displayed groups are abelian without any connectivity assumption.
  source : H.ShortComplex ℓ
  H.ShortComplex.Incoming source = πAb (3 + n) L₀.F
  H.ShortComplex.Middle source = πAb (2 + n) L₁.F
  H.ShortComplex.Outgoing source = πAb (1 + n) L₂.F
  H.ShortComplex.incoming source = compGroupHom (L₀.projection (3 + n)) (L₁.boundary (2 + n))
  H.ShortComplex.outgoing source = compGroupHom (L₁.projection (2 + n)) (L₂.boundary (1 + n))
  H.ShortComplex.square-zero source x =
    cong (L₂.boundary (1 + n) .fst)
      (L₁.projection-boundary-zero (2 + n) (L₀.projection (3 + n) .fst x))
    ∙ IsGroupHom.pres1 (L₂.boundary (1 + n) .snd)

  target : H.ShortComplex ℓ
  H.ShortComplex.Incoming target = πAb (2 + n) L₂.F
  H.ShortComplex.Middle target = πAb (1 + n) L₃.F
  H.ShortComplex.Outgoing target = πAb n L₄.F
  H.ShortComplex.incoming target = compGroupHom (L₂.projection (2 + n)) (L₃.boundary (1 + n))
  H.ShortComplex.outgoing target = compGroupHom (L₃.projection (1 + n)) (L₄.boundary n)
  H.ShortComplex.square-zero target x =
    cong (L₄.boundary n .fst)
      (L₃.projection-boundary-zero (1 + n) (L₂.projection (2 + n) .fst x))
    ∙ IsGroupHom.pres1 (L₄.boundary n .snd)

  window : W.SecondaryWindow ℓ
  W.SecondaryWindow.source window = source
  W.SecondaryWindow.target window = target
  W.SecondaryWindow.B window = πAb (2 + n) X₂
  W.SecondaryWindow.C window = πAb (2 + n) X₃
  W.SecondaryWindow.boundary window = L₁.projection (2 + n)
  W.SecondaryWindow.step window = L₂.forward (2 + n)
  W.SecondaryWindow.layer window = L₃.boundary (1 + n)
  W.SecondaryWindow.priorBoundary window = L₂.projection (2 + n)
  W.SecondaryWindow.nextLayer window = L₂.boundary (1 + n)
  W.SecondaryWindow.source-outgoing window e = refl
  W.SecondaryWindow.target-incoming window e = refl
  W.SecondaryWindow.boundary-source-incoming window e =
    L₁.projection-boundary-zero (2 + n) (L₀.projection (3 + n) .fst e)
  W.SecondaryWindow.target-outgoing-layer window c =
    cong (L₄.boundary n .fst) (L₃.projection-boundary-zero (1 + n) c)
    ∙ IsGroupHom.pres1 (L₄.boundary n .snd)
  W.SecondaryWindow.nextLayer-after-step window = L₂.boundary-forward-zero (1 + n)
  W.SecondaryWindow.exact-next-layer window = L₂.kernel-boundary (1 + n)
  W.SecondaryWindow.exact-step window = L₂.kernel-forward (2 + n)

  -- This is the previously checked quotient/lift d₂ construction,
  -- instantiated by the actual homotopy groups and maps just constructed.
  -- In particular d₂ is a genuine AbGroupHom, with independence of lift,
  -- representative independence, and the explicit lift computation.
  module Differential = W.Construction window

  geometric-d₂ : AbGroupHom Differential.SH.Homology Differential.TH.Homology
  geometric-d₂ = Differential.d2Hom
