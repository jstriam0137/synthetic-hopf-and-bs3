{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CartesianSphericalCellDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Continuation.CurriedSphericalLoopCalibration as Coeff
import HopfInvariantOne.Continuation.CurriedSphericalSlantSuspension as Calib
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant
import HopfInvariantOne.Continuation.CartesianLeftIncidenceFactor as Left
import HopfInvariantOne.Continuation.CartesianRightCycleVanishes as Right
import HopfInvariantOne.Continuation.CartesianRightLayerArrow as Arrow
import HopfInvariantOne.Continuation.CartesianLoopIncidenceChart as Loop

module At {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) (p q : ℕ) (v : S₊∙ q →∙ cofib∙ (g .fst)) where
  private
    d = p + q
    Z = EM∙ ℤ/2 d
    e = ≃∙map (Coeff.step d)
    module I = Loop.At (e .fst) (e .snd) (f .fst) (g .fst)
    G = cofib∙ (g .fst)
    F = cofib∙ (f .fst)
    module T = Slant.At.Along F (suc p) q v

  module OnLeft {A′ : Pointed₀} (h : A′ →∙ A) where
    private
      H = cofib∙ (h .fst)
      module S = Slant.At.Along H p q v
      module L = Complex.Differential h f ℤ/2 p
      module U (u : H ⋀∙ G →∙ Z) = Left.At (e .fst) (e .snd) (h .fst) (f .fst) (g .fst) u
      δ = L.Geometric.layer-differential
      module N = Slant.Pullback δ (idfun∙ G) (suc p) q v
    d₁ = ST.map (I.Left.differential (h .fst))
    abstract
      slant-differential : (z : coHomRed d ℤ/2 (H ⋀∙ G)) → T.slant (d₁ z) ≡ L.differential .fst (S.slant z)
      slant-differential = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (λ k → T.slant ST.∣ k ∣₂) (U.factors u)
        ∙ N.natural ST.∣ Smash.uncurry (U.raised u) ∣₂
        ∙ cong (coHomFun∙ (suc p) δ) (cong (λ w → Slant.At.Along.slant (Susp∙ (typ H)) (suc p) q w ST.∣ Smash.uncurry (U.raised u) ∣₂) (∘∙-idʳ v)
          ∙ Calib.At.Along.natural H p q v (U.curried u)
          ∙ cong (λ z → L.S.up {A = H} .fst (S.slant ST.∣ z ∣₂)) (U.curried-reads u))
        ∙ cong (λ k → k .fst (S.slant ST.∣ u ∣₂)) (sym L.differential-is-layer-pullback)

  module OnRight {C′ : Pointed₀} (h : C′ →∙ C) (cycle : Arrow.At.differential (f .fst) (h .fst) (g .fst) ∘∙ v ≡ const∙ _ _) where
    private
      H = cofib∙ (h .fst)
      module R (u : F ⋀∙ H →∙ Z) = Right.At.On (e .fst) (e .snd) (f .fst) (h .fst) (g .fst) u (S₊∙ q) v cycle
    d₁ = ST.map (I.Right.differential (h .fst))
    abstract
      restriction-zero : (z : coHomRed d ℤ/2 (F ⋀∙ H)) →
        coHomFun∙ (suc d) (idfun∙ F ⋀→∙ v) (d₁ z) ≡ 0ₕ∙ (suc d)
      restriction-zero = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂ (R.vanishes u)
