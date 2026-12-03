{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SphereAxisAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substComposite; substCommSlice)
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; _⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Continuation.SphereAxisLayerCoefficient as Cup

module At (S : Pointed₀) (P : ℕ) (u : coHomRed P ℤ/2 S) {A B : Pointed₀} (f : A →∙ B)
  (q Q d : ℕ) (grade : P + q ≡ d) (out : d ≡ P + Q) (right : q ≡ Q) where
  private
    axis = idfun∙ S ⋀→∙ f
    ε = PointedArrow.quotient axis
    X = S ⋀∙ B
    K : Pointed₀ → ℕ → Type₀
    K Y n = coHomRed n ℤ/2 Y
    module C = Cup.At.AtLayer S P u f q
    cup : (n : ℕ) → K B n → K X (P + n)
    cup n = Cross.At.cross S B P n u
  oriented : (v : K (PointedArrow.Cofiber f) q) →
    subst (K X) out (coHomFun∙ d ε (C.in-degree d grade .fst v)) ≡
    cup Q (subst (K B) right (coHomFun∙ q (PointedArrow.quotient f) v))
  oriented v = cong (subst (K X) out)
    (sym (substCommSlice (K (PointedArrow.Cofiber axis)) (K X) (λ n → coHomFun∙ n ε) grade (C.coefficient .fst v))
    ∙ cong (subst (K X) grade) (C.quotient v))
    ∙ sym (substComposite (K X) grade out (cup q y))
    ∙ cong (λ p → subst (K X) p (cup q y)) (isSetℕ _ _ (grade ∙ out) (cong (P +_) right))
    ∙ substCommSlice (K B) (λ n → K X (P + n)) cup right y
    where
    y : K B q
    y = coHomFun∙ q (PointedArrow.quotient f) v
