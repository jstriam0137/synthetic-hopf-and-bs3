{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPathRadialData where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.FinData.Base as F
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (into; pair)
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (disk-arrow)
open import HopfInvariantOne.Geometry.ColoredJoinTotalAttachment using (module Extra)
import HopfInvariantOne.Geometry.ColoredJoinLayerSummands as Sum
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as Coeff
import HopfInvariantOne.Geometry.ColoredJoinCommonConnecting as Common
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as Faces
import HopfInvariantOne.Geometry.ColoredJoinPathIncidence as Paths

module PathCell (B : Type₀) (b₀ : B) (m s t : ℕ) (v : L.Label m (suc s))
  (i : F.Fin (suc (suc s))) where
  U = L.At.Total B b₀ v
  Bar = L.At.A.Loops B b₀ s
  d = s + t
  Z = EM∙ ℤ/2 d
  raw = Sum.Disk.enter U (into (pair (suc s)))
  Local = coHomRed (suc d) ℤ/2 (cofib∙ (disk-arrow U s .fst))
  scalar : EM ℤ/2 t → typ (Loops s Z)
  scalar = Coeff.Cohomology.scalar U ℤ/2 s t .fst .fst
  module On (f : Bar → EM ℤ/2 t) where
    deleted : U → EM ℤ/2 t
    deleted z = f (L.At.A.face B b₀ (Faces.position i) (L.At.chart B b₀ v .fst z))
    ψ : Bar → typ (Loops s Z)
    ψ z = scalar (f z)
    source : Local
    source = Paths.At.Coefficient.X.actual B b₀ m s d v i ℤ/2 ψ
    middle : Local
    middle = Common.At.value U s d ℤ/2 (λ z → scalar (deleted z)) i
    result : Local
    result = coHomFun∙ {A = cofib∙ (disk-arrow U s .fst)} {B = cofib∙ raw} {G = ℤ/2}
      (suc d) (≃∙map (Extra.remove raw)) (Coeff.Cohomology.radial U ℤ/2 (suc s) t .fst ST.∣ deleted ∣₂)
