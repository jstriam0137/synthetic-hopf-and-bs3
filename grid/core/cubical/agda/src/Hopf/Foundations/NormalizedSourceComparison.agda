{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedSourceComparison where

-- A named statement keeps instantiated source comparison endpoints shared.
-- The proof is the ordinary normalized-map composition law, including its
-- full normalization path.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition
open import Hopf.Foundations.NormalizedAssociativity using (sourceThroughComposedEnvironment)

module Construction {ℓX ℓS ℓT ℓU ℓB ℓD : Level}
  {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {U : Type ℓU}
  {B : Type ℓB} {D : Type ℓD}
  (unit : X → S) (wholeConstant : X → T) (localConstant : X → U)
  (constant : X → B) (restrictSection : B → D)
  (wholeEnvironment : NormalizedMap unit wholeConstant)
  (localEnvironment : NormalizedMap unit localConstant)
  (restriction : NormalizedMap wholeConstant localConstant)
  (environmentPath : composeNormalized unit wholeConstant localConstant
    wholeEnvironment restriction ≡ localEnvironment)
  (wholeReader : NormalizedMap wholeConstant constant)
  (localReader : NormalizedMap localConstant (λ x → restrictSection (constant x)))
  (readerPath : postcomposeNormalized wholeConstant constant restrictSection wholeReader
    ≡ composeNormalized wholeConstant localConstant
      (λ x → restrictSection (constant x)) restriction localReader)
  where

  Statement : Type (ℓ-max ℓX (ℓ-max ℓS ℓD))
  Statement = postcomposeNormalized unit constant restrictSection
      (composeNormalized unit wholeConstant constant wholeEnvironment wholeReader)
    ≡ composeNormalized unit localConstant (λ x → restrictSection (constant x))
        localEnvironment localReader

  comparison : Statement
  comparison = sourceThroughComposedEnvironment unit wholeConstant localConstant
    constant restrictSection wholeEnvironment localEnvironment restriction
    environmentPath wholeReader localReader readerPath

  value : (s : S) → restrictSection (fst wholeReader (fst wholeEnvironment s))
    ≡ fst localReader (fst localEnvironment s)
  value s = cong (λ pair → fst pair s) comparison
