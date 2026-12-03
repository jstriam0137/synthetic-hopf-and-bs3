{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AxisVertexAmbient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Smash
import HopfInvariantOne.Geometry.SpecifiedLayerCochainMap as Layer
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module At {S′ S B′ B X′ X : Pointed₀} (f : S′ →∙ S) (g : B′ →∙ B) (step : X′ →∙ X)
  (vert : S ⋀∙ B →∙ X) (prev : S ⋀∙ B′ →∙ X′) where
  private
    axis = idfun∙ S ⋀→∙ g
    module F = PointedArrow f
    module G = PointedArrow g
    module C = Smash.Right S g
    right = idfun∙ S ⋀→∙ G.quotient
    left = F.quotient ⋀→∙ idfun∙ G.Cofiber
    both = F.quotient ⋀→∙ G.quotient
    split : left ∘∙ right ≡ both
    split = sym (⋀→∙-comp (idfun∙ S) F.quotient G.quotient (idfun∙ G.Cofiber))
      ∙ cong₂ _⋀→∙_ (∘∙-idˡ F.quotient) (∘∙-idʳ G.quotient)
    Q = PointedArrow.quotient step
  module Into {Y′ Y : Pointed₀} (t : Y′ →∙ Y) (a : X′ →∙ Y′) (b : X →∙ Y)
    (e : b ∘∙ step ≡ t ∘∙ a) (e′ : (b ∘∙ vert) ∘∙ axis ≡ t ∘∙ (a ∘∙ prev)) where
    private
      module V = Layer.Arrow step t a b e
      module W = Layer.Arrow axis t (a ∘∙ prev) (b ∘∙ vert) e′
    module In (d : ℕ) (slot : F.Cofiber ⋀∙ G.Cofiber →∙ PointedArrow.Cofiber step) where
      private
        module P = Exact.Functor ℤ/2 d
        H : Pointed₀ → Type₀
        H = coHomRed d ℤ/2
        pull : {U V : Pointed₀} → U →∙ V → H V → H U
        pull = coHomFun∙ {G = ℤ/2} d
      geometric : H (PointedArrow.Cofiber t) → H (S ⋀∙ G.Cofiber)
      geometric z = pull left (pull slot (V.map d .fst z))
      axial : H (PointedArrow.Cofiber t) → H (S ⋀∙ G.Cofiber)
      axial z = pull C.backward (W.map d .fst z)
      abstract
        agrees : ((v : H (PointedArrow.Cofiber step)) → pull both (pull slot v) ≡ pull (Q ∘∙ vert) v) →
          (z : H (PointedArrow.Cofiber t)) → pull right (geometric z) ≡ pull right (axial z)
        agrees at-vertex z = P.compose right left (pull slot v) ∙ cong (λ j → pull j (pull slot v)) split
          ∙ at-vertex v ∙ sym (P.compose vert Q v) ∙ cong (pull vert) (V.augmented d z)
          ∙ P.compose vert b u ∙ sym (W.augmented d z)
          ∙ cong (λ j → pull j w) (sym C.backward-quotient) ∙ sym (P.compose right C.backward w)
          where
          v : H (PointedArrow.Cofiber step)
          v = V.map d .fst z
          w : H (PointedArrow.Cofiber axis)
          w = W.map d .fst z
          u : H Y
          u = pull (PointedArrow.quotient t) z
