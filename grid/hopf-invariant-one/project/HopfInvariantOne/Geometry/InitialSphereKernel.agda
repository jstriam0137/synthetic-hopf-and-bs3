{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.InitialSphereKernel where

-- The first-stage sphere fiber has precisely the kernel of the literal
-- fundamental coordinate as its bottom homotopy group. Its next target
-- group vanishes because the coordinate Eilenberg--Mac Lane space does.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Fin.Properties using (isPropFin1)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.Group.Base using (πIso)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
import HopfInvariantOne.Geometry.FiniteEMTower as Tower
import HopfInvariantOne.Geometry.EMHomotopySupport as Support
import HopfInvariantOne.Geometry.FiberKernelIso as Kernel

module Construction (k : ℕ) where
  module I = Initial.Initial (suc k)
  N = 2 + k
  P = Tower.EMProduct I.coordinates
  E = EM∙ ℤ/2 N

  singleton-iso : Iso (typ P) (typ E)
  Iso.fun singleton-iso = I.coordinate .fst
  Iso.inv singleton-iso x j = x
  Iso.sec singleton-iso x = refl
  Iso.ret singleton-iso u = funExt λ j → cong u (isPropFin1 fzero j)

  singleton : P ≃∙ E
  singleton = isoToEquiv singleton-iso , refl

  off : isContr (πAb (suc k) P .fst)
  off = isOfHLevelRespectEquiv 0 (invEquiv (πIso singleton (2 + k) .fst))
    (Support.Support.off-degree-contractible ℤ/2 (suc k) N
      (λ p → <-irrefl (subst (N <_) (sym p) (≤-refl {m = suc N}))))

  module Bottom = Kernel.Construction I.S.q k off
  bottom-kernel = Bottom.equivalence
  bottom-inclusion = Bottom.projection
