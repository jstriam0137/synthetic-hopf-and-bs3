{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleProjectiveIndependence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Geometry.EMAdmissibleMaximalRead as Maximal
import HopfInvariantOne.Geometry.EMAdmissibleBlockObservation as Observation
import HopfInvariantOne.Geometry.EMAdmissibleBlockFiberReads as Fiber
import HopfInvariantOne.Geometry.ProjectiveBlockMaximalCoefficient as Coeff
import HopfInvariantOne.Geometry.EMAdmissibleMaskIndependence as MaskIn

module At (k D : ℕ) where
  private module O = Observation.At k D using (l; module Row)
  module Pair (a b : Mask O.l) where
    private
      module H = O.Row b using (value; b; term)
      module F = Fiber.At k D H.b using (vacant; singleton)
      module P = Coeff.At.From O.l a b (H.value a) (F.vacant a) (F.singleton a)
        using (reads; coefficient)
    open P public using (reads; coefficient)
  module In (t : ℕ) (le : t ≤ D) where
    module M = Maximal.At k D t le using (Index; Probes; module From)
    probes : M.Probes
    M.Probes.observe probes b = O.Row.observe (b .fst) t
    M.Probes.blocks probes a b = Pair.reads (a .fst) (b .fst)
    M.Probes.expansion probes a b small = O.Row.computes (b .fst) t a ∙ Pair.coefficient (a .fst) (b .fst)
    abstract
      independence : MaskIn.At.In.G.independent k D t le
      independence = M.From.independent probes

independent : (k D t : ℕ) (le : t ≤ D) → MaskIn.At.In.G.independent k D t le
independent k D t le = At.In.independence k D t le
