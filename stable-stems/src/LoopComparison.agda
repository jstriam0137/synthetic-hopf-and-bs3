{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module LoopComparison where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import BS3OctonionicProjection using (projection)
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import LoopTransfer
import BS3MarkedProjection as Marked

module D = Supplements.Construction Polar.agreement using
  (BS3∙; sphere-to-loops; module LoopOctonion)
module T = LoopTransfer.On (S₊∙ 3) D.BS3∙ D.sphere-to-loops
open Marked.Data using (canonical; module Action; module M)

-- This is the remaining meridian computation. The endpoint corrections
-- are the paths called twist in NormalizedAction.On.
Agreement : Type₀
Agreement = (z x y : S₊ 3) → Action.action z x y ≡ canonical z x y

abstract
  normalized-loop : Action.N.normalize canonical ≡ canonical
  normalized-loop = Action.N.fixed canonical T.left T.middle

  associators : Agreement → M.plane-associator ≡ canonical
  associators h = Action.identify canonical T.left T.middle
    (funExt λ z → funExt λ x → funExt λ y → h z x y)

  projections : Agreement → projection ≡ D.LoopOctonion.projection
  projections h = Marked.Data.compare T.left T.middle
    (funExt λ z → funExt λ x → funExt λ y → h z x y)
