{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ExternalCupCofiberQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Can
import HopfInvariantOne.Geometry.CofiberCohomologyExact as LES
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup

module Left {A B : Pointed₀} (f : A →∙ B) (Y : Pointed₀) (p q : ℕ) where
  private
    iy = idfun∙ Y
    module L = LES.Exact f ℤ/2 p using (module C; quotient-pullback)
    module S = Can.Left f Y using (forward; forward-quotient)
    module T = LES.Exact (f ⋀→∙ iy) ℤ/2 (p + q) using (module C; quotient-pullback)
  abstract
    formula : (z : coHomRed p ℤ/2 L.C.Cofiber) (y : coHomRed q ℤ/2 Y)
      → T.quotient-pullback .fst (coHomFun∙ (p + q) S.forward (Cup.At.cross L.C.Cofiber Y p q z y))
        ≡ Cup.At.cross B Y p q (L.quotient-pullback .fst z) y
    formula z y = LES.Functor.compose ℤ/2 (p + q) T.C.quotient S.forward _
      ∙ cong (λ h → coHomFun∙ (p + q) h (Cup.At.cross L.C.Cofiber Y p q z y)) S.forward-quotient
      ∙ Cup.Pullback.natural L.C.quotient iy p q z y
      ∙ cong (Cup.At.cross B Y p q (L.quotient-pullback .fst z)) (LES.Functor.identity ℤ/2 q Y y)

module Right (X : Pointed₀) {B C : Pointed₀} (g : B →∙ C) (p q : ℕ) where
  private
    ix = idfun∙ X
    module R = LES.Exact g ℤ/2 q using (module C; quotient-pullback)
    module S = Can.Right X g using (forward; forward-quotient)
    module T = LES.Exact (ix ⋀→∙ g) ℤ/2 (p + q) using (module C; quotient-pullback)
  abstract
    formula : (x : coHomRed p ℤ/2 X) (z : coHomRed q ℤ/2 R.C.Cofiber)
      → T.quotient-pullback .fst (coHomFun∙ (p + q) S.forward (Cup.At.cross X R.C.Cofiber p q x z))
        ≡ Cup.At.cross X C p q x (R.quotient-pullback .fst z)
    formula x z = LES.Functor.compose ℤ/2 (p + q) T.C.quotient S.forward _
      ∙ cong (λ h → coHomFun∙ (p + q) h (Cup.At.cross X R.C.Cofiber p q x z)) S.forward-quotient
      ∙ Cup.Pullback.natural ix R.C.quotient p q x z
      ∙ cong (λ y → Cup.At.cross X C p q y (R.quotient-pullback .fst z)) (LES.Functor.identity ℤ/2 p X x)
