{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalSphereExternalRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain

module At (b w : ℕ) (fits : w ≤ suc b) (range : Grading.Cutoffs)
  (tail : Canonical.Factor.Continuation (suc b) w fits) where
  private
    module F = Canonical.Factor.On (suc b) w fits tail using (X; step)
    module S = Sphere.Window.At (suc b) w fits 5 using (first; X)
    tower : Stages.Window.Tower (suc b) w fits 6 S.X
    tower = S.first , tail
    module U = Rows.Window.On b w fits range tower using (module Comparison; module Chosen)
    module C = Chain.Window (suc b) w fits range using (module Row)
    module B = Bar.In range using (B; free-leading)
  open U.Comparison public using (Comparison; comparison)
  shift : ℕ → ℕ
  shift p = suc ((6 ∸ p) + suc b)
  module With (chosen : Comparison) where
    private
      module R = U.Chosen chosen using (v0; v1; v2; v3; v4; v5)
      Layer : ℕ → ℕ → AbGroup ℓ-zero
      Layer p r = coHomRedGr (shift p + r) ℤ/2 (cofib∙ (F.step p .fst))
    -- Six genuine rows: the comparison uses stages zero through five.
    -- The continued tower has identity projections from stage six on.
    unit : (p r : ℕ) → r ≤ w → AbGroupHom (B.B r p) (Layer p r)
    unit 0 = R.v0
    unit 1 = R.v1
    unit 2 = R.v2
    unit 3 = R.v3
    unit 4 = R.v4
    unit 5 = R.v5
    unit (suc (suc (suc (suc (suc (suc p)))))) r bound = trivGroupHom
    full : (p r : ℕ) → r ≤ w → AbGroupHom (B.free-leading r p) (Layer p r)
    full 0 r bound = C.Row.In.In.extension (tower .fst) 0 R.v0 r bound
    full 1 r bound = C.Row.In.In.extension (tower .snd .fst) 1 R.v1 r bound
    full 2 r bound = C.Row.In.In.extension (tower .snd .snd .fst) 2 R.v2 r bound
    full 3 r bound = C.Row.In.In.extension (tower .snd .snd .snd .fst) 3 R.v3 r bound
    full 4 r bound = C.Row.In.In.extension (tower .snd .snd .snd .snd .fst) 4 R.v4 r bound
    full 5 r bound = C.Row.In.In.extension (tower .snd .snd .snd .snd .snd .fst) 5 R.v5 r bound
    full (suc (suc (suc (suc (suc (suc p)))))) r bound = trivGroupHom
