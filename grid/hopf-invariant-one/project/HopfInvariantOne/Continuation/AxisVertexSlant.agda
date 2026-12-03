{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AxisVertexSlant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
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
import HopfInvariantOne.Continuation.SphericalSmashAmbientRead as Same
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant
import HopfInvariantOne.Continuation.AxisVertexAmbient as Vertex

module At {S′ B″ B′ B X′ X : Pointed₀} (p k : ℕ) (f : S′ →∙ S₊∙ p) (h : B″ →∙ B′) (g : B′ →∙ B)
  (step : X′ →∙ X) (vert : S₊∙ p ⋀∙ B →∙ X) (prev : S₊∙ p ⋀∙ B′ →∙ X′) where
  private
    S = S₊∙ p
    q = 3 + k
    d = p + q
    l = PointedArrow.quotient f
    ε = PointedArrow.quotient g
    Q = PointedArrow.Cofiber g
    L = PointedArrow.Cofiber f
    axis = idfun∙ S ⋀→∙ g
    module N = Reps.At {ℓ-zero} (suc k)
    pull : {U V : Pointed₀} → U →∙ V → coHomRed d ℤ/2 V → coHomRed d ℤ/2 U
    pull = coHomFun∙ {G = ℤ/2} d
  module Into {Y′ Y : Pointed₀} (t : Y′ →∙ Y) (a : X′ →∙ Y′) (b : X →∙ Y)
    (e : b ∘∙ step ≡ t ∘∙ a) (e′ : (b ∘∙ vert) ∘∙ axis ≡ t ∘∙ (a ∘∙ prev))
    (slot : L ⋀∙ Q →∙ PointedArrow.Cofiber step) where
    private
      module V = Vertex.At.Into.In f g step vert prev t a b e e′ d slot
      module G = Layer.Arrow step t a b e
    module On (x : πAb k (fiber∙ g) .fst) (z : πAb k B″ .fst)
      (lifted : πAbMap k (Fiber.projection g) .fst x ≡ πAbMap k h .fst z) (ghost : Kills h (2 + k))
      (y : S₊∙ q →∙ Q) (rep : N.cl y ≡ D.relative-to-cofiber k g .fst x) where
      private
        module E = Same.At.Along h g k p x z lifted ghost y rep
        module A = Slant.At S p q
        module Left = Slant.At L p q
      abstract
        agrees : ((v : coHomRed d ℤ/2 (PointedArrow.Cofiber step)) →
          pull (l ⋀→∙ ε) (pull slot v) ≡ pull (PointedArrow.quotient step ∘∙ vert) v) →
          (u : coHomRed d ℤ/2 (PointedArrow.Cofiber t)) →
          coHomFun∙ p l (Left.Along.slant y (pull slot (G.map d .fst u))) ≡ A.Along.slant y (V.axial u)
        agrees at-vertex u = cong (λ j → coHomFun∙ p l (Left.Along.slant j v)) (sym (∘∙-idʳ y))
          ∙ sym (Slant.Pullback.natural l (idfun∙ Q) p q y v)
          ∙ E.slants (V.geometric u) (V.axial u) (V.agrees at-vertex u)
          where
          v : coHomRed d ℤ/2 (L ⋀∙ Q)
          v = pull slot (G.map d .fst u)
