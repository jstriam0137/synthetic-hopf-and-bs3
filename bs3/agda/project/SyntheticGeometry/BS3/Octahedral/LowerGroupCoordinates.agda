{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.LowerGroupCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
import SyntheticGeometry.Cellular.CohomologyContraction as CC
import SyntheticGeometry.Cellular.LowerOrbit.CharacterPushout as F
import SyntheticGeometry.Cellular.LowerOrbit.SecondExactness as E
import SyntheticGeometry.Cellular.LowerOrbit.DiagonalExtension as D
import SyntheticGeometry.Cellular.LowerOrbit.LowerTestAssembly as A
import SyntheticGeometry.BS3.Octahedral.CharacterCoordinates as C

module Geometry {ℓJ ℓU ℓV ℓL ℓT : Level}
  {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV} {L : Type ℓL} {T : Type ℓT}
  (u : J → U) (v : J → V) (j : J)
  (l : P.Pushout u v → L) (r : P.Pushout u v → T) where

  module Diagram = F.Diagram u v j l r
  module Algebra = C.Diagram
    (πGr 0 Diagram.J∙) (πGr 0 Diagram.U∙) (πGr 0 Diagram.V∙)
    (πGr 0 Diagram.L∙) (πGr 0 Diagram.T∙)
    (πHom 0 Diagram.ju) (πHom 0 Diagram.jv)
    (compGroupHom (πHom 0 Diagram.iu) (πHom 0 Diagram.lp))
    (compGroupHom (πHom 0 Diagram.iv) (πHom 0 Diagram.lp))
    (compGroupHom (πHom 0 Diagram.iu) (πHom 0 Diagram.rp))
    (compGroupHom (πHom 0 Diagram.iv) (πHom 0 Diagram.rp))

  open Algebra public using (Coordinates)

  lifting : {ℓC : Level} → Coordinates → Diagram.CharacterLifting ℓC
  lifting = Algebra.lifting

  lower-tests : {ℓC : Level} (base : P.Pushout u v)
    → isConnected 2 J → isConnected 2 U → isConnected 2 V
    → isConnected 2 L → isConnected 2 T
    → Coordinates → D.DiagonalExtension ℓC v
    → ((G : AbGroup ℓC) → E.Diagram.ExactAt u v l r (EM∙ G 3))
    → ((G : AbGroup ℓC) → MV.Tests.NullRestrictions l r base (EM G 3))
    → CC.PushoutTests.Test l r base ℓC 2 × CC.PushoutTests.Test l r base ℓC 3
  lower-tests base cj cu cv cl ct coordinates =
    A.Diagram.from-third u v j l r base cj cu cv cl ct (lifting coordinates)
