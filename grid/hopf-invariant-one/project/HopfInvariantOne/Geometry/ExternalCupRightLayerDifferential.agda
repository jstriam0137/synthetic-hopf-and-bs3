{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ExternalCupRightLayerDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙)
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Smash
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Geometry.ExternalCupCofiberQuotient as Quotient
import HopfInvariantOne.Geometry.ExternalCupRightConnecting as Connecting
import HopfInvariantOne.Geometry.ReducedExternalCupTensor as Cup
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Change
import HopfInvariantOne.Algebra.TensorDirectSum as T

module At (X : Pointed₀) {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (i j : ℕ) where
  private
    p = 3 + i
    q = 3 + j
    d = p + q
    ix = idfun∙ X
    module F = Smash.Right X f using (forward)
    module G = Smash.Right X g using (forward)
    module L = Complex.Differential f g ℤ/2 q using (module F; module Q; module E; differential)
    module D = Complex.Differential (ix ⋀→∙ f) (ix ⋀→∙ g) ℤ/2 d using (module F; module Q; module L; differential)
    module U = Cup.At X L.F.Cofiber p q using (L; R; cup)
    module V = Cup.At X L.Q.Cofiber p (suc q) using (L; R; cup)
  from-tensor : AbGroupHom (U.L ⨂ U.R) (coHomRedGr d ℤ/2 D.F.Cofiber)
  from-tensor = compGroupHom U.cup (coHomHom∙ d F.forward)
  to-layer : AbGroupHom (V.L ⨂ V.R) (coHomRedGr (suc d) ℤ/2 D.Q.Cofiber)
  to-layer = compGroupHom (compGroupHom V.cup (Change.Transport.hom (X ⋀∙ L.Q.Cofiber) (p + suc q) (suc d) (+-suc p q))) (coHomHom∙ (suc d) G.forward)
  tensor-differential : AbGroupHom (U.L ⨂ U.R) (V.L ⨂ V.R)
  tensor-differential = inducedHom⨂ idGroupHom L.differential
  abstract
    square : (z : (U.L ⨂ U.R) .fst) → D.differential .fst (from-tensor .fst z) ≡ to-layer .fst (tensor-differential .fst z)
    square = T.Tensor.hom-agreement U.L U.R (coHomRedGr (suc d) ℤ/2 D.Q.Cofiber)
      (compGroupHom from-tensor D.differential) (compGroupHom tensor-differential to-layer)
      (λ x y → cong (D.L.connecting .fst) (Quotient.Right.formula X f p q x y)
        ∙ Connecting.At.boundary X g i j x (L.E.quotient-pullback .fst y))
