{-# OPTIONS --safe --cubical --guardedness #-}
module StandardProjectiveClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.S1 using (S¹; _·_; rotIsEquiv)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SequentialColimit as Colim
import Cubical.HITs.Susp as S
import Cubical.Homotopy.Hopf as Hopf
import Cubical.Homotopy.HopfInvariant.HopfMap as Invariant
import Cubical.ZCohomology.Groups.CP2 as Plane
import LowerCayleyDickson as Double
import LowerLineComparisons as Compare
import LowerProjectiveClient as Lower
import RealTowerComparison as R

real-stages : (n : ℕ) → R.Standard n ≃ Lower.R.HP n
real-stages = R.stage

real-inclusions : (n : ℕ) (x : R.Standard n) →
  real-stages (suc n) .fst (P.inl x) ≡ Lower.R.inclusion n (real-stages n .fst x)
real-inclusions = R.inclusions

real-families : (n : ℕ) (x : R.Standard n) → Lower.R.principal n (real-stages n .fst x) ≃ R.classify n x .fst
real-families = R.tautological

real-colimit : (Colim.SeqColim R.standard-sequence , Colim.incl {n = 0} (P.inr tt)) ≃∙ (R.B , R.base)
real-colimit = R.standard-colimit-pointed

module Std = Hopf.S¹Hopf

standard-hopf : (z : S₊ 2) → Double.H.Family z ≡ Std.HopfSuspS¹ z
standard-hopf S.north = refl
standard-hopf S.south = refl
standard-hopf (S.merid a i) j = ua (equivEq {e = Double.H.left a} {f = (a ·_) , rotIsEquiv a}
  (funExt (Double.agrees a)) j) i

complex-total : Lower.K.Total 1 ≃ Std.TotalHopf
complex-total = compEquiv Compare.complex-line-total (Σ-cong-equiv-snd (λ z → pathToEquiv (standard-hopf z)))

complex-plane : Lower.K.HP 2 ≃ Plane.CP²
complex-plane = compEquiv (Lower.K.Successor.successor 1)
  (P.pushoutEquiv (Lower.K.projection 1) (λ _ → tt) fst (λ _ → tt)
    complex-total Compare.complex-base (idEquiv Unit) refl refl)

line-in-plane : (x : Lower.K.HP 1) → complex-plane .fst (Lower.K.inclusion 1 x) ≡ P.inl (Compare.complex-base .fst x)
line-in-plane x = refl

hopf-invariant-plane : Lower.K.HP 2 ≃ Invariant.CP²
hopf-invariant-plane = compEquiv complex-plane (isoToEquiv Plane.CP²≡CP2)
