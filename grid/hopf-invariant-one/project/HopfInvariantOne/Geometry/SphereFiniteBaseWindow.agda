{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereFiniteBaseWindow where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (πIso)
import HopfInvariantOne.Geometry.InitialSphereKernel as First
import HopfInvariantOne.Geometry.EMHomotopySupport as EM
import HopfInvariantOne.Geometry.PositiveEMResolutionStage as Positive
import HopfInvariantOne.Geometry.TowerSecondaryWindow as T
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; module FiberLES)
import HopfInvariantOne.ExactCouple.FiniteWindow as W

-- For every continuation of the fundamental sphere fiber, the off-degree
-- initial relative group vanishes. The two lower exactness witnesses come
-- directly from the fiber sequences of the specified maps.
module AfterFirst (k n : ℕ) (off : ¬ (2 + k ≡ 5 + n))
  {X₂ X₃ X₄ X₅ : Pointed₀}
  (i₁ : X₂ →∙ First.Construction.I.S.next k) (i₂ : X₃ →∙ X₂)
  (i₃ : X₄ →∙ X₃) (i₄ : X₅ →∙ X₄) where
  private module F = First.Construction k
  private module I = F.I

  tower : T.TowerSix ℓ-zero
  tower = record
    { X₀ = S₊∙ (2 + k) ; X₁ = I.S.next ; X₂ = X₂ ; X₃ = X₃
    ; X₄ = X₄ ; X₅ = X₅
    ; i₀ = I.S.projection ; i₁ = i₁ ; i₂ = i₂
    ; i₃ = i₃ ; i₄ = i₄ }

  module Page = T.Window tower n
  private module L₀ = FiberLES I.S.projection
  private module L₁ = FiberLES i₁

  initial-relative-contractible : isContr (πAb (2 + n) L₀.F .fst)
  initial-relative-contractible = isOfHLevelRespectEquiv 0 (invEquiv (comparison .fst))
    (EM.Support.off-degree-contractible ℤ/2 (3 + n) (2 + k) off)
    where comparison = compGroupEquiv (I.S.layer-homotopy-equivalence (2 + n)) (πIso F.singleton (4 + n))

  lower : W.LowerDiagram Page.window
  lower .W.LowerDiagram.D0 = πAb (2 + n) (S₊∙ (2 + k))
  lower .W.LowerDiagram.D1 = πAb (2 + n) I.S.next
  lower .W.LowerDiagram.E0 = πAb (2 + n) L₀.F
  lower .W.LowerDiagram.lower0 = L₀.forward (2 + n)
  lower .W.LowerDiagram.lower1 = L₁.forward (2 + n)
  lower .W.LowerDiagram.boundary0 = L₀.projection (2 + n)
  lower .W.LowerDiagram.exact-at-D1 = L₀.kernel-forward (2 + n)
  lower .W.LowerDiagram.exact-at-B = L₁.kernel-forward (2 + n)
  lower .W.LowerDiagram.E0-vanishes = λ x → isContr→isProp initial-relative-contractible x _

  open W.FiniteBaseCase Page.window lower public using (finite-base-d2-image)


module At (k n : ℕ) (off : ¬ (2 + k ≡ 5 + n)) where
  private
    module F₂ = Positive.At (First.Construction.I.S.next k)
    module F₃ = Positive.At F₂.next
    module F₄ = Positive.At F₃.next
    module F₅ = Positive.At F₄.next
  open AfterFirst k n off F₂.projection F₃.projection F₄.projection F₅.projection public
