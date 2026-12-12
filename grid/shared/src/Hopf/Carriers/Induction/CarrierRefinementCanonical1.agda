{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementCanonical1 where

-- Factor carrier change through the actual environment constructor.
-- The ambient target region is only proposition-valued: it is not
-- assumed solid.  Program uniqueness is used only before interpretation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
import Hopf.Carriers.Induction.CarrierRestrictionData1 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData1 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData2 as Refinement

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

  translateImage : {U : SP.Region} {V : SP.Ambient} → LP.Image U V → SP.Image U V
  translateImage image p u d t = image p u d (j p d t)

  translateTotal1 : {U : SP.Region} {V : SP.Ambient} → LP.TotalProgram1 U V → SP.TotalProgram1 U V
  translateTotal1 pair = translateImage (fst pair) , tt*

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (refine1; pair1)

    abstract
      translateMake1 : (U : SP.Region) (V : SP.Ambient) (program : LP.TotalProgram1 U V) →
        composeNormalized (Target.const9 V {X = X}) (Large.constEnv1 U) (Small.constEnv1 U)
          (Large.makePair1 U V program) (R.pair1 U)
        ≡ Small.makePair1 U V (translateTotal1 program)
      translateMake1 U V program i =
        (λ s → R.refine1 U (fst (Large.makePair1 U V program) s)) ,
        (λ x → sym (lUnit refl) i)

      factorization1 : (U : SP.Region) (V : SP.Ambient)
        (propV : (d : D) → isProp (V d))
        (largeProgram : LP.TotalProgram1 U V) (smallProgram : SP.TotalProgram1 U V) →
        composeNormalized (Target.const9 V {X = X}) (Large.constEnv1 U) (Small.constEnv1 U)
          (Large.makePair1 U V largeProgram) (R.pair1 U)
        ≡ Small.makePair1 U V smallProgram
      factorization1 U V propV largeProgram smallProgram =
        translateMake1 U V largeProgram
        ∙ cong (Small.makePair1 U V)
          (SP.totalProp1 U V propV (translateTotal1 largeProgram) smallProgram)
