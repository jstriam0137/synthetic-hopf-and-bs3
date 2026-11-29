{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementCanonicalCell2 where

-- Factor carrier change through the actual environment constructor.
-- The ambient target region is only proposition-valued: it is not
-- assumed solid.  Program uniqueness is used only before interpretation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; normalizedMapsContractible)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
import Hopf.Carriers.Induction.CarrierRestrictionData2 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData1 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData2 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementCanonical1 as Previous

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T K : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (propK : (p : C) (d : D) → isProp (K p d))
  (insideT : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (insideK : (q p : C) → pr q p → (d : D) → K q d → K p d)
  (j : (p : C) (d : D) → T p d → K p d)
  (X : Type ℓ) where

  module SP = Programs.Construction C D pr le weak rank ident T propT insideT
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
  module Target = Small.Target
  module Old = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (translateImage; translateTotal1)
  open Old public

  localLeft1 : (p : C) → SP.TotalProgram1 (SP.Below p) (K p)
  localLeft1 p = translateTotal1
    (LP.canonicalTotal1 (LP.Below p) (K p) (propK p) (LP.insideImage p))

  localRight1 : (p : C) → SP.TotalProgram1 (SP.Below p) (K p)
  localRight1 p = SP.mapTotal1 (j p)
    (SP.canonicalTotal1 (SP.Below p) (T p) (propT p) (SP.insideImage p))

  abstract
    localProgram1 : (p : C) → localLeft1 p ≡ localRight1 p
    localProgram1 p = SP.totalProp1 (SP.Below p) (K p) (propK p) _ _

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localBefore1; localAfter1; localComparison1)

    abstract
      interpretedLocalProgram1 : (p : C) → R.localBefore1 p ≡ R.localAfter1 p
      interpretedLocalProgram1 p =
        cong (Small.makePair1 (SP.Below p) (K p)) (localProgram1 p)

      localComparisonIsProgram1 : (p : C) →
        R.localComparison1 p ≡
          cong (Small.makePair1 (SP.Below p) (K p)) (localProgram1 p)
      localComparisonIsProgram1 p =
        isProp→isSet (isContr→isProp (normalizedMapsContractible
          (Target.const9 (K p) {X = X} , solidK p)
          (Small.constEnv1 (SP.Below p))))
          (R.localBefore1 p) (R.localAfter1 p)
          (R.localComparison1 p) (interpretedLocalProgram1 p)

  translateTotal2 : (U : SP.Region) (V : SP.Ambient)
    (propV : (d : D) → isProp (V d)) → LP.TotalProgram2 U V → SP.TotalProgram2 U V
  translateTotal2 U V propV pair =
    SP.canonicalTotal2 U V propV (translateImage (fst pair))

  translatedCellPath1 : (U : SP.Region) (V : SP.Ambient)
    (propV : (d : D) → isProp (V d)) (pair : LP.TotalProgram2 U V)
    (p : C) (r : rank p ≡ 1) (u : SP.Certificate U p) →
    Path (SP.TotalProgram1 (SP.Below p) V)
      (SP.directImage (translateImage (fst pair)) u , tt*)
      (SP.mapTotal1 (SP.cellInclusion (translateImage (fst pair)) u)
        (SP.canonicalTotal1 (SP.Below p) (T p) (propT p) (SP.insideImage p)))
  translatedCellPath1 U V propV pair p r u =
    cong translateTotal1 (LP.cellProgram2 (snd pair) p r u)
    ∙ cong (SP.mapTotal1 (LP.cellInclusion (fst pair) u)) (localProgram1 p)

  abstract
    translatedCellAgrees1 : (U : SP.Region) (V : SP.Ambient)
      (propV : (d : D) → isProp (V d)) (pair : LP.TotalProgram2 U V)
      (p : C) (r : rank p ≡ 1) (u : SP.Certificate U p) →
      translatedCellPath1 U V propV pair p r u
      ≡ SP.cellProgram2 (snd (translateTotal2 U V propV pair)) p r u
    translatedCellAgrees1 U V propV pair p r u =
      isProp→isSet (SP.totalProp1 (SP.Below p) V propV) _ _ _ _
