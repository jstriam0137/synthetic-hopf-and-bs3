{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalCupTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.EvaluationBilinearity as Linear
import HopfInvariantOne.Geometry.EvaluationOperations as Op
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Ev
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Product
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.LeftSphereCupRead as Cup

module At (Q Z : Pointed₀) (i q : ℕ) (e : Z ≃∙ (S₊∙ (2 + i) ⋀∙ Q)) where
  private
    p = 2 + i
    d = p + q
    S = S₊∙ p
    T = S₊∙ q
    forward : Z →∙ S ⋀∙ Q
    forward = ≃∙map e
    back : S ⋀∙ Q →∙ Z
    back = ≃∙map (invEquiv∙ e)
    module P = Exact.Functor ℤ/2 d
    module F = Gen.Top p
    module G = Gen.Top q
    module K = Gen.Top d
    module E = Product.At p q
    module R = RingStr (ℤ/2Ring .snd)
    pull : {X Y : Pointed₀} → X →∙ Y → coHomRed d ℤ/2 Y → coHomRed d ℤ/2 X
    pull = coHomFun∙ {G = ℤ/2} d
  coefficient : coHomRed q ℤ/2 Q → coHomRed d ℤ/2 Z
  coefficient x = pull forward (Cup.At.cup Q p q x)
  decode : coHomRed d ℤ/2 Z → coHomRed q ℤ/2 Q
  decode u = Cup.At.read Q p q (pull back u)
  abstract
    expand : (u : coHomRed d ℤ/2 Z) → u ≡ coefficient (decode u)
    expand u = sym (P.compose forward back u ∙ cong (λ h → pull h u) (≃∙→ret/sec∙ e .fst) ∙ P.identity Z u)
      ∙ cong (pull forward) (Cup.At.expansion Q p q (pull back u))

  module Along (y : T →∙ Q) (o : K.S ≃∙ (S ⋀∙ T)) where
    private
      vertex : K.S →∙ S ⋀∙ Q
      vertex = (idfun∙ S ⋀→∙ y) ∘∙ ≃∙map o
      rep : K.S →∙ Z
      rep = back ∘∙ vertex
      a : πAb (i + q) Z .fst
      a = Reps.At.cl {ℓ-zero} (i + q) rep
      module V = Op.Evaluation (i + q) {X = Z}
    form : Full.Forms.G Z d .fst
    form .fst = Linear.Pairing.evaluate-cohom-hom (i + q) a
    form .snd = funExt λ { (j , ne , op , v) → V.different-degree-operation-zero j ne op v a }
    abstract
      computes : (u : coHomRed q ℤ/2 Q) → form .fst .fst (coefficient u) ≡ G.read (coHomFun∙ q y u)
      computes u = Ev.At.evaluate (i + q) rep (coefficient u)
        ∙ cong K.read (sym (P.compose vertex back (coefficient u))
          ∙ cong (pull vertex) (P.compose back forward v ∙ cong (λ h → pull h v) (≃∙→ret/sec∙ e .snd) ∙ P.identity (S ⋀∙ Q) v))
        ∙ E.Oriented.on-representatives o (idfun∙ S) y F.generator u
        ∙ cong (R._· G.read (coHomFun∙ q y u)) (cong F.read (Exact.Functor.identity ℤ/2 p S F.generator) ∙ F.read-one)
        ∙ R.·IdL (G.read (coHomFun∙ q y u))
        where
        v : coHomRed d ℤ/2 (S ⋀∙ Q)
        v = Cup.At.cup Q p q u
