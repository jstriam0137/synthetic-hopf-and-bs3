{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseCartesianHeadDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to first; inr to later)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.StaircaseLayerCohomologySum as Wedge
import HopfInvariantOne.Continuation.CurriedSphericalLoopCalibration as Coeff
import HopfInvariantOne.Continuation.CartesianLoopIncidenceChart as Loop
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.StaircaseCartesianIncidentInputs as Inputs
import HopfInvariantOne.Continuation.StaircaseAttachingDifferential as Sum
import HopfInvariantOne.Continuation.StaircaseCartesianHeadSource as Head
import HopfInvariantOne.Continuation.StaircaseCartesianIncidentReadback as Read
import HopfInvariantOne.Continuation.StaircaseCartesianRawHead as Actual
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (d n i j : ℕ) where
  private
    r = suc (n + j)
    m = suc n
    e = ≃∙map (Coeff.step d)
    module S = Slot.At F G f g
    module L = Layers.At F G f g
    module D = Complex.Differential (L.L.V.step (suc m) i j) (L.L.V.step m i j) ℤ/2 d
    module K = Head.At F G f g n i j
    module T = Read.At F G f g n i j d
    module I = Loop.At (e .fst) (e .snd) (f i .fst) (g r .fst)
    module W = Wedge.At.On L.grid ℤ/2 d (suc m) i j
    module P = Inputs.At F G f g ℤ/2 d n i j
    module A = AbGroupStr (coHomRedGr (suc d) ℤ/2 (S.CF i ⋀∙ S.CG r) .snd)
    back = ≃∙map (invEquiv∙ K.C.X.equivalence)
    module Raw = Actual.At F G f g n i j using (aligns)
    X = S.CF i ⋀∙ S.CG r
    xmap : X →∙ S.layer m i j
    xmap = S.raw 0 m i j
    δ = Cof.connecting (K.M.d .fst)
    same : (l : typ X) → δ (xmap .fst l) ≡ δ (K.M.B.cofiber-map .fst (T.source .fst l))
    same l = cong {x = xmap .fst l} {y = K.H.enter (K.C.vertex .fst (back .fst l))} δ (Raw.aligns l)
      ∙ K.connects (back .fst l)
    module N = Sum.At.Along F G f g ℤ/2 d m i j (first tt) {X = X} xmap T.source same
  abstract
    computes : (z : coHomRed d ℤ/2 (S.layer (suc m) i j)) →
      coHomFun∙ (suc d) (S.raw 0 m i j) (D.differential .fst z) ≡
        ST.map (I.Right.differential (g (suc r) .fst)) (coHomFun∙ d (S.raw 0 (suc m) i j) z)
        A.+ ST.map (I.Left.differential (f (suc i) .fst)) (coHomFun∙ d (S.raw 1 m i j) z)
    computes z = N.On.computes z ∙ cong₂ A._+_
      (T.right (W.values z (first tt)) ∙ cong (ST.map (I.Right.differential (g (suc r) .fst))) (P.right z))
      (T.left (W.values z (later (first tt))) ∙ cong (ST.map (I.Left.differential (f (suc i) .fst))) (P.left z))
