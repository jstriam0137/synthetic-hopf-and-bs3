{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSlantOperations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice; subst⁻Subst)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Basis
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Continuation.SphericalOperationCartan as Cartan
import HopfInvariantOne.Continuation.SphericalSquareCartan as Sq
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant

module At (X Y : Pointed₀) (k m e : ℕ) (v : S₊∙ (suc m) →∙ Y)
  (small : e < suc k) (large : e < suc (k + suc m)) (θ : Basis.At.Free e .fst) where
  private
    p = suc k
    q = suc m
    S = S₊∙ q
    T = X ⋀∙ Y
    Z = X ⋀∙ S
    inc = idfun∙ X ⋀→∙ v
    H : Pointed₀ → ℕ → Type₀
    H A d = coHomRed d ℤ/2 A
    deg = Sq.At.degree X p m e
    module Low = Slant.At X p q
    module High = Slant.At X (p + e) q
    module Op = Act.At (k + q) e large θ using (module On; natural)
    small-action = Act.At.On.action k e small θ X
    on-sphere = Op.On.action Z .fst
    on-smash = Op.On.action T .fst
  abstract
    natural : (z : H T (p + q)) →
      High.Along.slant v (subst (H T) (sym deg) (on-smash z)) ≡
      small-action .fst (Low.Along.slant v z)
    natural z = High.injects _ _ (sym (High.Along.normalized v (subst (H T) (sym deg) (on-smash z)))
      ∙ sym (substCommSlice (H T) (H Z) (λ d → coHomFun∙ d inc) (sym deg) (on-smash z))
      ∙ cong (subst (H Z) (sym deg))
        (sym (Op.natural inc z) ∙ cong on-sphere (Low.Along.normalized v z)
        ∙ sym (Cartan.At.In.natural X m (Gen.Top.generator q) k e small large (Low.Along.slant v z) θ))
      ∙ subst⁻Subst (H Z) deg (High.sphere-cross (small-action .fst (Low.Along.slant v z))))
