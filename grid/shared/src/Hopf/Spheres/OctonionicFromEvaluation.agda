{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.OctonionicFromEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊)
open import Hopf.Spheres.Index using (octonionic; octonionic⁺; Sphere)
import Hopf.Carriers.FiniteGridCarrier as Input
import Hopf.Homotopy.UniformGridTranslationsFromEvaluation as Trans
import Hopf.Spheres.UnitSectionsThroughRefinement8 as Unit
import Hopf.Spheres.PairGridSwapCarrierEvaluation9 as Swap
import Hopf.Spheres.PositiveHopf as Hopf

module T = Trans.Construction octonionic (Input.At.concrete octonionic) using (module M; module WithReadbacks; e)
module Given (native : Swap.Construction.BaseEvaluationData octonionic (Sphere octonionic) 8) where
  module Read = Unit.Octonionic (Sphere octonionic) native using (leftSection; rightSection)
  module Axes = T.WithReadbacks (Read.leftSection T.M.identitySection) (Read.rightSection T.M.identitySection) using (leftTranslation; rightTranslation)
  module Endpoint = Hopf.Construction octonionic⁺ T.e T.M.multiply Axes.leftTranslation Axes.rightTranslation
  open Endpoint public using (hspace; multiply; family; totalEquiv; fiberChart; fibersMerely; northChart; southChart)

  octonionicHopf : S₊ 15 → S₊ 8
  octonionicHopf = Endpoint.projection
