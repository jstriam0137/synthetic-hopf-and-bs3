{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveTensorCoordinate where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; 0ₕ)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveExternalCupTensor as T
import HopfInvariantOne.Geometry.ProjectiveCupDegrees as Degrees

module At (A : Type₀) (d : ℕ) where
  module J = Degrees.At d using (Labels; p; q)
  H : ℕ → Type₀
  H = λ n → coHom n ℤ/2 (A × RP.X)
  abstract
    cell : (i : J.Labels) → coHom (J.p i) ℤ/2 A → coHom d ℤ/2 (A × RP.X)
    cell = T.At.In.E.basic A d
    coord : (i : J.Labels) → AbGroupHom (coHomGr d ℤ/2 (A × RP.X)) (coHomGr (J.p i) ℤ/2 A)
    coord = T.At.In.O.coefficient A d
    agrees : (i : J.Labels) (w : J.p i + J.q i ≡ d) (h : coHom (J.p i) ℤ/2 A) → subst H w (T.At.cross A (J.p i) (J.q i) h) ≡ cell i h
    agrees = T.At.In.agrees A d
    same : (i : J.Labels) (h : coHom (J.p i) ℤ/2 A) → coord i .fst (cell i h) ≡ h
    same i h = funExt⁻ (T.At.In.E.reads A d (T.At.In.T.mapping A d) i h) i ∙ T.At.In.E.on A d i h
    other : (i j : J.Labels) → (i ≡ j → ⊥) → (h : coHom (J.p i) ℤ/2 A) → coord j .fst (cell i h) ≡ 0ₕ (J.p j)
    other i j e h = funExt⁻ (T.At.In.E.reads A d (T.At.In.T.mapping A d) i h) j ∙ T.At.In.E.off A d i j e h
