{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderSphereCupFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.EMModTwoEndomorphisms as End
import HopfInvariantOne.Geometry.SmashSphereFirstRestriction as Sphere
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.SmashCupCartan as Cup
import HopfInvariantOne.Geometry.SmashMapping as Adj
import HopfInvariantOne.Geometry.SmashZero as Zero

private
  K = EM∙ ℤ/2
  end-equiv : (d : ℕ) {P : Pointed₀} (p : K d ≡ P) (f : K d →∙ P)
    (nonzero : f ≡ const∙ (K d) P → Empty.⊥) → isEquiv (f .fst)
  end-equiv d = J (λ P _ → (f : K d →∙ P) → (f ≡ const∙ (K d) P → Empty.⊥) → isEquiv (f .fst)) base
    where
    base : (f : K d →∙ K d) → (f ≡ const∙ (K d) (K d) → Empty.⊥) → isEquiv (f .fst)
    base f nonzero with End.classify d f
    ... | false , e = Empty.rec (nonzero (sym e))
    ... | true , e = subst (λ u → isEquiv (u .fst)) e (idIsEquiv _)

module At (d q : ℕ) where
  private
    S = S₊∙ q
    Z = K (d + q)
    U = K d
    V = K q
    T = (S →∙ Z ∙)
    g = Gen.Top.gen q
    cup = Cup.cup d q
    w = cup ∘∙ (idfun∙ U ⋀→∙ g)
    c = Iso.inv (Adj.adjunctionIso U S Z) w
    chart : U ≡ T
    chart = Sphere.target-chart q d ∙ cong (λ n → (S →∙ K n ∙)) (+-comm q d)
    basis : {B : Pointed₀} (h : B →∙ U) → w ∘∙ (h ⋀→∙ idfun∙ S) ≡ cup ∘∙ (h ⋀→∙ g)
    basis h = ∘∙-assoc cup (idfun∙ U ⋀→∙ g) (h ⋀→∙ idfun∙ S)
      ∙ cong (cup ∘∙_) (sym (⋀→∙-comp h (idfun∙ U) (idfun∙ S) g)
        ∙ cong₂ _⋀→∙_ (∘∙-idʳ h) (∘∙-idˡ g))

    uncur = Adj.uncurry {A = U} {B = S} {C = Z}
    nonzero : c ≡ const∙ U T → Empty.⊥
    nonzero e = Gen.At.fundamental-nonzero d q
      (cong ST.∣_∣₂ (sym (basis (Gen.Top.gen d)) ∙ cong (_∘∙ (Gen.Top.gen d ⋀→∙ idfun∙ S))
        (sym (Iso.sec (Adj.adjunctionIso U S Z) w) ∙ cong uncur e ∙ Adj.uncurry-constant U S Z)
        ∙ →∙Homogeneous≡ (isHomogeneousEM (d + q)) refl))
    coeff : U ≃∙ T
    coeff = (c .fst , end-equiv d chart c nonzero) , c .snd

  coefficient-chart : U ≃∙ T
  coefficient-chart = coeff

  module From (Y : Pointed₀) (u : Y ⋀∙ S →∙ Z) where
    private
      curried = Iso.inv (Adj.adjunctionIso Y S Z) u
      back = ≃∙map (invEquiv∙ coeff)
    coefficient : Y →∙ U
    coefficient = back ∘∙ curried
    abstract
      factors : u ≡ cup ∘∙ (coefficient ⋀→∙ g)
      factors = sym (Iso.sec (Adj.adjunctionIso Y S Z) u)
        ∙ cong (Adj.uncurry {A = Y} {B = S} {C = Z})
          (sym (∘∙-idʳ curried) ∙ cong (_∘∙ curried) (sym (≃∙→ret/sec∙ coeff .snd))
            ∙ ∘∙-assoc c back curried)
        ∙ sym (Adj.uncurry-precompose {A = Y} {A' = U} {B = S} {C = Z} coefficient c)
        ∙ cong (_∘∙ (coefficient ⋀→∙ idfun∙ S)) (Iso.sec (Adj.adjunctionIso U S Z) w)
        ∙ basis coefficient
      restriction : {B : Pointed₀} (f : B →∙ S) (null : g ∘∙ f ≡ const∙ B V) →
        u ∘∙ (idfun∙ Y ⋀→∙ f) ≡ const∙ (Y ⋀∙ B) Z
      restriction {B} f null = cong (_∘∙ (idfun∙ Y ⋀→∙ f)) factors
        ∙ ∘∙-assoc cup (coefficient ⋀→∙ g) (idfun∙ Y ⋀→∙ f)
        ∙ cong (cup ∘∙_) (sym (⋀→∙-comp (idfun∙ Y) coefficient f g)
          ∙ Zero.Coherent.right-null Y U B V (coefficient ∘∙ idfun∙ Y) null)
        ∙ →∙Homogeneous≡ (isHomogeneousEM (d + q)) (funExt λ _ → cup .snd)

  module Pure (Y : Pointed₀) (h : Y →∙ U) where
    private
      raw = cup ∘∙ (h ⋀→∙ g)
      back = ≃∙map (invEquiv∙ coeff)
      adj = Adj.adjunctionIso Y S Z
      square : Iso.fun adj (c ∘∙ h) ≡ raw
      square = sym (Adj.uncurry-precompose {A = Y} {A' = U} {B = S} {C = Z} h c)
        ∙ cong (_∘∙ (h ⋀→∙ idfun∙ S)) (Iso.sec (Adj.adjunctionIso U S Z) w) ∙ basis h
    abstract
      cancels : From.coefficient Y raw ≡ h
      cancels = cong (back ∘∙_) (cong (Iso.inv adj) (sym square) ∙ Iso.ret adj (c ∘∙ h))
        ∙ sym (∘∙-assoc back c h) ∙ cong (_∘∙ h) (≃∙→ret/sec∙ coeff .fst) ∙ ∘∙-idʳ h
