{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.RegradedAxisVertexSlant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Transport using (subst⁻; substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.SpecifiedLayerCochainMap as Layer
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Smash
import HopfInvariantOne.Continuation.AxisVertexSlant as Vert
import HopfInvariantOne.Continuation.SphericalAxisSlantScalar as Scalar
import HopfInvariantOne.Continuation.SphericalAxisCycle as Test
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant

private
  H : Pointed₀ → ℕ → Type₀
  H Z n = coHomRed n ℤ/2 Z

module At {S′ B″ B′ B X′ X : Pointed₀} (i j : ℕ) (f : S′ →∙ S₊∙ (3 + i)) (h : B″ →∙ B′) (g : B′ →∙ B)
  (step : X′ →∙ X) (vert : S₊∙ (3 + i) ⋀∙ B →∙ X) (prev : S₊∙ (3 + i) ⋀∙ B′ →∙ X′) where
  private
    p = 3 + i
    k = suc j
    q = 3 + k
    S = S₊∙ p
    L = PointedArrow.Cofiber f
    Q = PointedArrow.Cofiber g
    Z = PointedArrow.Cofiber step
    l = PointedArrow.quotient f
    axis = idfun∙ S ⋀→∙ g
    Z′ = PointedArrow.Cofiber axis
    module N = Reps.At {ℓ-zero} (suc k)
    module T = Gen.Top p
    module C = Smash.Right S g
    pull : {U V : Pointed₀} → U →∙ V → H V (p + q) → H U (p + q)
    pull = coHomFun∙ {G = ℤ/2} (p + q)
  module Into {Y′ Y : Pointed₀} (t : Y′ →∙ Y) (a : X′ →∙ Y′) (b : X →∙ Y)
    (e : b ∘∙ step ≡ t ∘∙ a) (e′ : (b ∘∙ vert) ∘∙ axis ≡ t ∘∙ (a ∘∙ prev))
    (slot : L ⋀∙ Q →∙ Z) where
    private
      module V = Vert.At.Into p k f h g step vert prev t a b e e′ slot
      module G = Layer.Arrow step t a b e
      module W = Layer.Arrow axis t (a ∘∙ prev) (b ∘∙ vert) e′
      Z₀ = PointedArrow.Cofiber t
    module On (x : πAb k (fiber∙ g) .fst) (z : πAb k B″ .fst)
      (lifted : πAbMap k (Fiber.projection g) .fst x ≡ πAbMap k h .fst z) (ghost : Kills h (2 + k))
      (y : S₊∙ q →∙ Q) (rep : N.cl y ≡ D.relative-to-cofiber k g .fst x)
      (d : ℕ) (grade : p + (3 + j) ≡ d) (grade′ : p + q ≡ suc d) where
      private
        module E = V.On x z lifted ghost y rep
        module A = Scalar.At.Along h g i j y d grade grade′
        module F = Test.At.Along h g i j y d grade grade′
        module U = Slant.At.Along S p q y
        module B′′ = Slant.At.Along L p q y
      augment : H Z (p + q) → H S p
      augment v = coHomFun∙ p l (B′′.slant (pull slot v))
      abstract
        compares : ((v : H Z (p + q)) → pull (l ⋀→∙ PointedArrow.quotient g) (pull slot v)
            ≡ pull (PointedArrow.quotient step ∘∙ vert) v) →
          (u : H Z₀ (suc d)) → T.read (augment (subst⁻ (H Z) grade′ (G.map (suc d) .fst u))) ≡ F.form .fst .fst (W.map (suc d) .fst u)
        compares at-vertex u = cong (λ z → T.read (augment z))
          (substCommSlice (H Z₀) (H Z) (λ n → G.map n .fst) (sym grade′) u)
          ∙ cong T.read (E.agrees at-vertex u′)
          ∙ cong (λ v → T.read (U.slant (pull C.backward v)))
            (sym (substCommSlice (H Z₀) (H Z′) (λ n → W.map n .fst) (sym grade′) u))
          ∙ A.scalar (W.map (suc d) .fst u)
          where
          u′ : H Z₀ (p + q)
          u′ = subst⁻ (H Z₀) grade′ u
