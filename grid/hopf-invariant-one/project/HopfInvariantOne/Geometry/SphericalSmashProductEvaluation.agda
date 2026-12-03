{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphericalSmashProductEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Coefficient
import HopfInvariantOne.Geometry.SphereFundamentalCross as Lines

Spherical : (n : ℕ) (A : Pointed₀) → Type₀
Spherical n A = ST.∥ S₊∙ n →∙ A ∥₂

evaluate : {A : Pointed₀} (n : ℕ) → coHomRed n ℤ/2 A → Spherical n A → Fin 2
evaluate n u = ST.rec (AbGroupStr.is-set (ℤ/2 .snd)) (λ f → Lines.Top.read n (coHomFun∙ n f u))

module At (p q : ℕ) {A B : Pointed₀} where
  private
    module K = Coefficient.At p q
    module C = K.Oriented K.orientation
    module R = RingStr (ℤ/2Ring .snd)

  product : Spherical p A → Spherical q B → Spherical (p + q) (A ⋀∙ B)
  product = ST.rec2 ST.squash₂ λ f g → ST.∣ (f ⋀→∙ g) ∘∙ ≃∙map K.orientation ∣₂

  abstract
    external-evaluation : (u : coHomRed p ℤ/2 A) (v : coHomRed q ℤ/2 B)
      (x : Spherical p A) (y : Spherical q B)
      → evaluate (p + q) (Cross.At.cross A B p q u v) (product x y) ≡ evaluate p u x R.· evaluate q v y
    external-evaluation u v = ST.elim2 (λ _ _ → isProp→isSet (AbGroupStr.is-set (ℤ/2 .snd) _ _))
      (λ f g → C.on-representatives f g u v)
