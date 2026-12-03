{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMSingleLoopBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω^→)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates as Coords
import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality as F
import HopfInvariantOne.Geometry.RelativeLoopedProjectionSquare as Shift
import HopfInvariantOne.Geometry.SingleLoopSecondaryShift as Target
import HopfInvariantOne.Geometry.SignedSingleLoopBoundary as S
import HopfInvariantOne.Serre.LESBoundaryInterchange as Sign

private
  minus : (x : ℤ/2 .fst) → AbGroupStr.-_ (ℤ/2 .snd) x ≡ x
  minus = ℤ/2-elim refl refl
  reflects : {A B : AbGroup ℓ-zero} (e : AbGroupEquiv A B) →
    ((z : B .fst) → AbGroupStr.-_ (B .snd) z ≡ z) → (x : A .fst) → AbGroupStr.-_ (A .snd) x ≡ x
  reflects {A} e self x = sym (retEq (e .fst) (AbGroupStr.-_ (A .snd) x))
    ∙ cong (invEq (e .fst)) (IsGroupHom.presinv (e .snd) x ∙ self _) ∙ retEq (e .fst) x

module At {X : Pointed₀} {L : EMCoordinates} (obs : Observations X L) where
  private
    f = Stage.projection obs
    F₀ = fiber∙ f
    h = F.stage-homogeneous obs
    module C = Coords.RelativeCoordinates obs using (relative-equivalence)
    self : (n : ℕ) (x : πAb n F₀ .fst) → AbGroupStr.-_ (πAb n F₀ .snd) x ≡ x
    self n = reflects (C.relative-equivalence n) (λ z → funExt λ j → funExt λ p → minus (z j p))
  abstract
    boundary : (n : ℕ) → Target.Row.Boundary f n
    boundary n = S.At.boundary f n h (self (suc n))
    looped : (r n : ℕ) → Target.Row.Boundary (Ω^→ r f) n
    looped r n = S.At.boundary (Ω^→ r f) n (Sign.Iterated.homogeneous f h r)
      (reflects (Shift.At.relative r (suc n) f) (self (r + suc n)))
