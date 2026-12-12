{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.UnitSections8 where

open import Cubical.Foundations.Prelude
open import Hopf.Spheres.Index using (octonionic)
import Hopf.Carriers.FiniteGridCarrier as Finite
import Hopf.Carriers.RankBounded.CanonicalEvaluation8 as Native
import Hopf.Spheres.ProductAxisEvaluation as Axis
import Hopf.Spheres.PairGridSwapCarrierEvaluation9 as Swap
import Hopf.Spheres.UnitSectionsThroughRefinement8 as Sections

module Octonionic (X : Type₀) where
  module P = Axis.Construction octonionic (Finite.At.concrete octonionic) X
  module D = P.D
  abstract
    baseEvaluation : Swap.Construction.BaseEvaluationData octonionic X 8
    baseEvaluation ident T propT inside solid model U V propV image inclusion faces bound =
      Native.Construction.Solid.At.native D.AmbientInput D.AmbientProper D.AmbientFace
        D.ambient-weaken D.ambient-rank ident T propT inside X solid
        model U V propV image inclusion faces bound
  open Sections.Octonionic X baseEvaluation public using (leftSection; rightSection)
