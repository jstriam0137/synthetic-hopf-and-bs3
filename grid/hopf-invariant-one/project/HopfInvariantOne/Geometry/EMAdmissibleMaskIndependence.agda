{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleMaskIndependence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.Nat.Order using (_≤_; zero-<suc)
open import Cubical.Data.Bool using (true)
import Cubical.Data.SumFin.Base as Ord
open import Cubical.Data.FinSet.Base using (FinSet; isFinOrd; isFinOrd→isFinSet; card)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
open import HopfInvariantOne.Serre.FiniteCoefficientTensor using (cohomology-double-zero)
import HopfInvariantOne.Serre.AdmissibleFiberMaskCount as MaskCount
import HopfInvariantOne.Algebra.FiniteBinaryGeneratorSaturation as Sat
import HopfInvariantOne.Serre.AdmissibleFiberMaskWindow as Win
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Chart
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as EM

module At (k D : ℕ) where
  module P = Chart.At k D using (Previous; value; module C; module B)
  module In (t : ℕ) (le : t ≤ D) where
    private
      module Cnt = MaskCount.At k D t le using (labels; rank)
      H = coHomGr t ℤ/2 P.B.X
      Index : FinSet ℓ-zero
      Index = P.C.Slice t , isFinOrd→isFinSet Cnt.labels
    module S = Sat.At Index H (EM.single k t) using (module Given; module C)
    module G = S.Given (P.value t) (cohomology-double-zero P.B.X t) using (synthesis; on-generator; independent; module From)
    Bound = card (_ , EM.single k t) ≤ 2 ^ Cnt.rank
  module From (ind : ∀ t (le : t ≤ D) → In.G.independent t le) (upper : ∀ t (le : t ≤ D) → In.Bound t le) where
    module InDegree (t : ℕ) (le : t ≤ D) = In.G.From t le (ind t le) (upper t le) using (chart; selected; missing)
    previous : P.Previous
    P.Previous.chart previous = InDegree.chart
    P.Previous.selected previous t le i = InDegree.selected t le i
    P.Previous.missing previous t le i j ne = InDegree.missing t le i j (λ p → ne (cong fst p))
