{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.DiagonalExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
import SyntheticGeometry.Cellular.CohomologyContraction as CC
import SyntheticGeometry.Cellular.LowerOrbit.SecondExactness as E

private
  variable
    ℓJ ℓU ℓV ℓL ℓT ℓC : Level

DiagonalExtension : {J : Type ℓJ} {V : Type ℓV} (ℓC : Level)
  (v : J → V) → Type (ℓ-max ℓJ (ℓ-max ℓV (ℓ-suc ℓC)))
DiagonalExtension {J = J} {V = V} ℓC v = (Z : Type ℓC)
  → isOfHLevel 4 Z → (f : J → Z)
  → PT.∥ (Σ[ g ∈ (V → Z) ] ((j : J) → g (v j) ≡ f j)) ∥₁

into-fourth : {J : Type ℓJ} {V : Type ℓV} (v : J → V)
  → DiagonalExtension ℓC v → (G : AbGroup ℓC) (z : EM G 4)
  → (f : J → (refl {x = z} ≡ refl))
  → PT.∥ (Σ[ g ∈ (V → (refl {x = z} ≡ refl)) ]
      ((j : J) → g (v j) ≡ f j)) ∥₁
into-fourth v extension G z = extension _ (hLevelEM G 4 z z refl refl)

module Diagram {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV}
  {L : Type ℓL} {T : Type ℓT} (u : J → U) (v : J → V)
  (l : P.Pushout u v → L) (r : P.Pushout u v → T) (base : P.Pushout u v) where

  third-fixup : DiagonalExtension ℓC v → (G : AbGroup ℓC)
    → E.Diagram.Fixup u v l r (EM∙ G 3)
  third-fixup extension G = extension _
    (isOfHLevelSuc 3 (hLevelEM G 3 _ _ refl refl))

  third-test : DiagonalExtension ℓC v
    → ((G : AbGroup ℓC) → E.Diagram.ExactAt u v l r (EM∙ G 3))
    → ((G : AbGroup ℓC) → MV.Tests.NullRestrictions l r base (EM G 3))
    → CC.PushoutTests.Test l r base ℓC 3
  third-test extension exactness null G = null G ,
    E.Diagram.third-difference u v l r base G (exactness G)
      (third-fixup extension G)

  second-test :
    ((G : AbGroup ℓC) → E.Diagram.ExactAt u v l r (EM∙ G 3))
    → ((G : AbGroup ℓC) → MV.Tests.LoopRestrictionsSurject l r base (EM G 2))
    → CC.PushoutTests.Test l r base ℓC 2
  second-test exactness characters G =
    E.Diagram.null-second u v l r base G (exactness G) , characters G
