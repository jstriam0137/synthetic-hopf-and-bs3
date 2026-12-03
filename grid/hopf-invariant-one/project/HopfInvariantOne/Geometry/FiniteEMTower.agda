{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMTower where

-- Actual finite towers of homotopy fibers of maps to finite products of
-- mod-two Eilenberg--Mac Lane spaces.  Coordinates are specified pointed
-- maps, so every stage and every fiber nullhomotopy is constructed.
-- No claim that arbitrary coordinates realize a Steenrod resolution is
-- made here: that is an additional mathematical realization problem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.RelativeLoopShift
open import HopfInvariantOne.Geometry.FiberSequence
open import HopfInvariantOne.Geometry.CofiberCounit
open import HopfInvariantOne.Geometry.TowerSecondaryWindow

record EMCoordinates : Type₀ where
  field
    count : ℕ
    degree : Fin count → ℕ

open EMCoordinates

EMProduct : EMCoordinates → Pointed₀
EMProduct L .fst = (j : Fin (count L)) → EM ℤ/2 (degree L j)
EMProduct L .snd j = 0ₖ (degree L j)

Observations : Pointed₀ → EMCoordinates → Type₀
Observations X L = (j : Fin (count L)) → X →∙ EM∙ ℤ/2 (degree L j)

evaluation : {X : Pointed₀} {L : EMCoordinates}
  → Observations X L → X →∙ EMProduct L
evaluation observations .fst x j = observations j .fst x
evaluation observations .snd = funExt (λ j → observations j .snd)

module Stage {X : Pointed₀} {L : EMCoordinates}
  (observations : Observations X L) where

  q : X →∙ EMProduct L
  q = evaluation observations

  next : Pointed₀
  next = fiber∙ q

  projection : next →∙ X
  projection = fst , refl

  -- The underlying nullhomotopy is literally the path stored in each
  -- fiber element.  The square below supplies its forced pointedness;
  -- constantPointed≡ is not used to replace this supplied nullhomotopy.
  projection-null : q ∘∙ projection ≡ const∙ next (EMProduct L)
  projection-null i .fst a = a .snd i
  projection-null i .snd j = hcomp (λ k → λ
    { (i = i0) → lUnit (q .snd) k j
    ; (i = i1) → pt (EMProduct L)
    ; (j = i0) → q .snd i
    ; (j = i1) → pt (EMProduct L) }) (q .snd (i ∨ j))

  null-value : (a : typ next)
    → (λ i → projection-null i .fst a) ≡ a .snd
  null-value a = refl

  layer-evaluation : cofib∙ (projection .fst) →∙ EMProduct L
  layer-evaluation = cofiber-extension∙ (projection .fst)
    (pt (EMProduct L)) (q .fst) (λ a → sym (a .snd))

  layer-evaluation-specified : layer-evaluation
    ≡ PointedArrow.specified-extension projection q projection-null
  layer-evaluation-specified = refl

  layer-evaluation-value : (x : typ X)
    → layer-evaluation .fst (inr x) ≡ q .fst x
  layer-evaluation-value x = refl

  layer-evaluation-glue : (a : typ next)
    → cong (layer-evaluation .fst) (push a) ≡ sym (a .snd)
  layer-evaluation-glue a = refl

  -- The homotopy fiber of the stage projection is canonically Ω of the
  -- displayed finite EM product, with the original q.snd retained.
  layer-equivalence = FiberSequence.canonical-fiber-equivalence q

  layer-homotopy-equivalence : (n : ℕ)
    → AbGroupEquiv (πAb n (fiber∙ projection)) (πAb (suc n) (EMProduct L))
  layer-homotopy-equivalence n = compGroupEquiv
    (πIso layer-equivalence (suc n))
    (homotopy-loop-shift-one n (EMProduct L))

-- A finite realization consists of the five explicit families of maps.
-- The spaces X₁,...,X₅ are definitions, not externally supplied spaces
-- accompanied by unproved assertions that they are homotopy fibers.
record Realization (X₀ : Pointed₀)
  (L₀ L₁ L₂ L₃ L₄ : EMCoordinates) : Type₀ where
  field
    observations₀ : Observations X₀ L₀
  module S₀ = Stage observations₀
  X₁ = S₀.next
  field
    observations₁ : Observations X₁ L₁
  module S₁ = Stage observations₁
  X₂ = S₁.next
  field
    observations₂ : Observations X₂ L₂
  module S₂ = Stage observations₂
  X₃ = S₂.next
  field
    observations₃ : Observations X₃ L₃
  module S₃ = Stage observations₃
  X₄ = S₃.next
  field
    observations₄ : Observations X₄ L₄
  module S₄ = Stage observations₄
  X₅ = S₄.next

  tower : TowerSix ℓ-zero
  TowerSix.X₀ tower = X₀
  TowerSix.X₁ tower = X₁
  TowerSix.X₂ tower = X₂
  TowerSix.X₃ tower = X₃
  TowerSix.X₄ tower = X₄
  TowerSix.X₅ tower = X₅
  TowerSix.i₀ tower = S₀.projection
  TowerSix.i₁ tower = S₁.projection
  TowerSix.i₂ tower = S₂.projection
  TowerSix.i₃ tower = S₃.projection
  TowerSix.i₄ tower = S₄.projection

  module GeometricWindow (n : ℕ) = Window tower n
