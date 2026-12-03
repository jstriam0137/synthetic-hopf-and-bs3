{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMPowerCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomEquiv)
import HopfInvariantOne.Geometry.FiniteEMPowerJoin as Join
import HopfInvariantOne.Geometry.FiniteProjectivePowers as RP

powers : (n k d : ℕ) → isFinSet (coHom d ℤ/2 (Join.Power (suc n) k))
powers zero = RP.finite
powers (suc n) k d = Join.Step.With.finite n k (powers n) d

single : (n d : ℕ) → isFinSet (coHom d ℤ/2 (EM ℤ/2 (suc n)))
single n d = EquivPresIsFinSet (coHomEquiv d point .fst) (powers n 1 d)
  where
  point : Iso (EM ℤ/2 (suc n)) (Join.Power (suc n) 1)
  Iso.fun point a _ = a
  Iso.inv point f = f F.zero
  Iso.sec point f = funExt λ { F.zero → refl ; (F.suc ()) }
  Iso.ret point a = refl
