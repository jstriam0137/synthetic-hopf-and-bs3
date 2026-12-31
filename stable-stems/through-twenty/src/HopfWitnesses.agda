{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module HopfWitnesses where

-- The marked η₃ and the quaternionic and octonionic projections
-- supply the attaching-map witnesses used in the S⁴⁶ calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; iso; compIso)
open import Cubical.Data.Nat.Order using (≤-refl; <→≢; _≤_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Hopf using (module S¹Hopf)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (raise)
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW
import CayleyDicksonPointedProjection as Quaternionic
import StemThree.SphereThomSqFour as Four
import BS3OctonionicProjection as Oct
import StemSeven.SqEight as Eight
import StemSeven.TopWitness as Top
open import HopfReader using (module At)
import RaisedHopf

ν = Quaternionic.projection-pointed
σ = Oct.projection
σ₄₆ : S₊∙ 53 →∙ S₊∙ 46
σ₄₆ = raise 14 7 38 σ
σ₅₃ : S₊∙ 60 →∙ S₊∙ 53
σ₅₃ = raise 14 7 45 σ
η₆₀ : S₊∙ 61 →∙ S₊∙ 60
η₆₀ = raise 3 2 57 η₃
η₆₁ : S₊∙ 62 →∙ S₊∙ 61
η₆₁ = raise 3 2 58 η₃
η₆₂ : S₊∙ 63 →∙ S₊∙ 62
η₆₂ = raise 3 2 59 η₃
ν₆₀ : S₊∙ 63 →∙ S₊∙ 60
ν₆₀ = raise 6 3 56 ν
ν₆₁ : S₊∙ 64 →∙ S₊∙ 61
ν₆₁ = raise 6 3 57 ν

private
  open S¹Hopf using (TotalHopf→JoinS¹S¹; JoinS¹S¹→TotalHopf;
    JoinS¹S¹→TotalHopf→JoinS¹S¹; TotalHopf→JoinS¹S¹→TotalHopf)
  module H = Thom.SphereFamily 0 2 (<→≢ (0 , refl)) north S¹Hopf.HopfSuspS¹
    (idEquiv (S₊ 1)) (isoToEquiv (compIso (iso TotalHopf→JoinS¹S¹ JoinS¹S¹→TotalHopf
       JoinS¹S¹→TotalHopf→JoinS¹S¹ TotalHopf→JoinS¹S¹→TotalHopf) (IsoSphereJoin 1 1)))

  abstract
    base : SqW.Witness (cofib∙ (fst HopfMap)) 2 2 ≤-refl
    base = Top.On.witness (cofib∙ (fst HopfMap)) 1 PT.∣ H.classes ∣₁

  module B = RaisedHopf.At 2 1 2 HopfMap ≤-refl base
  module A = RaisedHopf.At 3 2 2 η₃ (B.bound 1) (B.persists 1)
  module Q = Quaternionic.Q.Hopf.Uniform
  module N = RaisedHopf.At 6 3 4 ν ≤-refl (Four.Family.witness Q.family Q.northChart Q.totalEquiv)
  module S = RaisedHopf.At 14 7 8 σ ≤-refl (Eight.On.witness σ Oct.spherical)

abstract
  sigma46 : At.Detects 46 8 53 σ₄₆
  sigma46 = S.detects 37 (7 , refl)

  sigma53 : At.Detects 53 8 60 σ₅₃
  sigma53 = S.detects 44 (7 , refl)

  eta60 : At.Detects 60 2 61 η₆₀
  eta60 = A.detects 56 (1 , refl)

  eta61 : At.Detects 61 2 62 η₆₁
  eta61 = A.detects 57 (1 , refl)

  eta62-bound : 2 ≤ 62
  eta62-bound = A.bound 59

  eta62-witness : SqW.Witness (cofib∙ (fst η₆₂)) 62 2 eta62-bound
  eta62-witness = A.persists 59

  eta62 : At.Detects 62 2 63 η₆₂
  eta62 = A.detects 58 (1 , refl)

  nu60 : At.Detects 60 4 63 ν₆₀
  nu60 = N.detects 55 (3 , refl)

  nu61 : At.Detects 61 4 64 ν₆₁
  nu61 = N.detects 56 (3 , refl)

  suspended : At.Detects 61 2 62 (suspMap 60 η₆₀)
  suspended = eta61
