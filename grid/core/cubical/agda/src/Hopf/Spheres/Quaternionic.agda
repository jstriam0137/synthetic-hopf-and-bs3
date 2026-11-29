{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.Quaternionic where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊)
open import Hopf.Spheres.Index using (quaternionic; quaternionic⁺; Sphere)
import Hopf.Carriers.FiniteGridCarrier as Input
import Hopf.Homotopy.UniformGridTranslationsFromEvaluation as Trans
import Hopf.Spheres.UnitSections4 as Unit
import Hopf.Spheres.PositiveHopf as Hopf

module T = Trans.Construction quaternionic (Input.At.concrete quaternionic)
module Read = Unit.Quaternionic (Sphere quaternionic)
module Axes = T.WithReadbacks (Read.leftSection T.M.identitySection) (Read.rightSection T.M.identitySection)
module Endpoint = Hopf.Construction quaternionic⁺ T.e T.M.multiply Axes.leftTranslation Axes.rightTranslation
open Endpoint public using (hspace; multiply; family; totalEquiv; fiberChart; fibersMerely; northChart; southChart)

quaternionicHopf : S₊ 7 → S₊ 4
quaternionicHopf = Endpoint.projection
