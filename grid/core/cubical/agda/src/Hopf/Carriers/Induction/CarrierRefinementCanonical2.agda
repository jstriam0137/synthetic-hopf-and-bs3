{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementCanonical2 where

-- Factor carrier change through the actual environment constructor.
-- The ambient target region is only proposition-valued: it is not
-- assumed solid.  Program uniqueness is used only before interpretation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; normalizedMapsContractible)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierRestrictionData2 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData2 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView2 as View
import Hopf.Carriers.Induction.CarrierRestrictionDataPathComposition1 as PathComposition
import Hopf.Carriers.Induction.CarrierRefinementCanonicalCell2 as Cells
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
  module V2 = View.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module Paths = PathComposition.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module Cell = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  open Cell using (translateImage; translateTotal1; translateTotal2; localLeft1; localProgram1;
    translatedCellPath1; translatedCellAgrees1)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
    module Local = Cell.Solid solidK

    directPair2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv2 U)
    directPair2 U V pair =
      (λ s → R.refine2 U (Large.makeEnv2 U V pair s)) , R.keep2 U

    abstract
      cellComparison2 : (U : SP.Region) (V : SP.Ambient)
        (propV : (d : D) → isProp (V d)) (pair : LP.TotalProgram2 U V)
        (p : C) (r : rank p ≡ 1) (u : SP.Certificate U p) →
        Paths.appendLocalProgramPath1 (SP.Below p) V (K p)
          (LP.cellInclusion (fst pair) u) (localLeft1 p)
          (cong translateTotal1 (LP.cellProgram2 (snd pair) p r u))
          (R.localComparison1 p)
        ≡ cong (Small.makePair1 (SP.Below p) V)
          (SP.cellProgram2 (snd (translateTotal2 U V propV pair)) p r u)
      cellComparison2 U V propV pair p r u =
        Paths.appendLocalProgramPathCoherence1 (SP.Below p) V (K p)
          (LP.cellInclusion (fst pair) u) (localLeft1 p)
          (cong translateTotal1 (LP.cellProgram2 (snd pair) p r u))
          (R.localComparison1 p)
        ∙ cong (λ comparison →
            cong (Small.makePair1 (SP.Below p) V)
              (cong translateTotal1 (LP.cellProgram2 (snd pair) p r u))
            ∙ cong (strictPrecomposeNormalized (Target.const9 V {X = X})
                (Target.res9 (LP.cellInclusion (fst pair) u) {X = X})
                (Small.constEnv1 (SP.Below p))) comparison)
            (Local.localComparisonIsProgram1 p)
        ∙ sym (cong-∙ (Small.makePair1 (SP.Below p) V)
            (cong translateTotal1 (LP.cellProgram2 (snd pair) p r u))
            (cong (SP.mapTotal1 (LP.cellInclusion (fst pair) u)) (localProgram1 p)))
        ∙ cong (cong (Small.makePair1 (SP.Below p) V))
            (translatedCellAgrees1 U V propV pair p r u)

      directFactorization2 : (U : SP.Region) (V : SP.Ambient)
        (propV : (d : D) → isProp (V d)) (pair : LP.TotalProgram2 U V) →
        directPair2 U V pair ≡ Small.makePair2 U V (translateTotal2 U V propV pair)
      directFactorization2 U V propV pair i = V2.assemble2 (Target.const9 V {X = X}) U
        (fst (V2.analyze2 (Target.const9 V {X = X}) U (directPair2 U V pair)) ,
         (λ p r u → cellComparison2 U V propV pair p r u i))

      factorization2 : (U : SP.Region) (V : SP.Ambient)
        (propV : (d : D) → isProp (V d))
        (largeProgram : LP.TotalProgram2 U V) (smallProgram : SP.TotalProgram2 U V) →
        composeNormalized (Target.const9 V {X = X}) (Large.constEnv2 U) (Small.constEnv2 U)
          (Large.makePair2 U V largeProgram) (R.pair2 U)
        ≡ Small.makePair2 U V smallProgram
      factorization2 U V propV largeProgram smallProgram =
        (λ i → (λ s → R.refine2 U (Large.makeEnv2 U V largeProgram s)) ,
          (λ x → sym (rUnit (R.keep2 U x)) i))
        ∙ directFactorization2 U V propV largeProgram
        ∙ cong (Small.makePair2 U V)
            (SP.totalProp2 U V propV (translateTotal2 U V propV largeProgram) smallProgram)
