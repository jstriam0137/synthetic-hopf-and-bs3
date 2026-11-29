{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.LowerTestAssembly where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
import SyntheticGeometry.Cellular.CohomologyContraction as CC
import SyntheticGeometry.Cellular.LowerOrbit.SecondExactness as E
import SyntheticGeometry.Cellular.LowerOrbit.DiagonalExtension as D
import SyntheticGeometry.Cellular.LowerOrbit.CharacterPushout as C

private
  variable
    ℓJ ℓU ℓV ℓL ℓT ℓC : Level

module Diagram {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV}
  {L : Type ℓL} {T : Type ℓT} (u : J → U) (v : J → V) (j : J)
  (l : P.Pushout u v → L) (r : P.Pushout u v → T) (base : P.Pushout u v)
  (connectedJ : isConnected 2 J) (connectedU : isConnected 2 U)
  (connectedV : isConnected 2 V) (connectedL : isConnected 2 L)
  (connectedT : isConnected 2 T) where

  from-third : C.Diagram.CharacterLifting u v j l r ℓC
    → D.DiagonalExtension ℓC v
    → ((G : AbGroup ℓC) → E.Diagram.ExactAt u v l r (EM∙ G 3))
    → ((G : AbGroup ℓC) → MV.Tests.NullRestrictions l r base (EM G 3))
    → CC.PushoutTests.Test l r base ℓC 2 × CC.PushoutTests.Test l r base ℓC 3
  from-third characters extension exactness null3 =
    D.Diagram.second-test u v l r base exactness
      (C.Diagram.Topology.second u v j l r
        connectedJ connectedU connectedV connectedL connectedT characters)
    , D.Diagram.third-test u v l r base extension exactness null3
