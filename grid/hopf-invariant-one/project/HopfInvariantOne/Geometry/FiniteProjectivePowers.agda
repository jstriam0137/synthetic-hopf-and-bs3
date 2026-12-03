{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteProjectivePowers where

-- All powers of the actual K(F₂,1), also in degree zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinData.FinSet using (isFinSetFinData)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΠ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomEquiv)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as E
import HopfInvariantOne.Geometry.ProjectiveCupDegrees as Degrees
import HopfInvariantOne.Geometry.ProjectiveExternalCupKunneth as K

open E.At RP.X using (Power; power-step; empty-power)
finite : (s d : ℕ) → isFinSet (coHom d ℤ/2 (Power s))
finite zero d = empty-power d
finite (suc s) d = EquivPresIsFinSet
  (compEquiv (K.At.Over.kunneth d (Power s) .fst) (coHomEquiv d (power-step s) .fst))
  (isFinSetΠ (F.Fin (suc d) , isFinSetFinData) (λ i → _ , finite s (Degrees.At.p d i)))
