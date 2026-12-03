{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphericalSuspendedPairingPost where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-idfun)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-identity-point)
open import HopfInvariantOne.Serre.SuspendedPairingTransport using (susp-identity)
import HopfInvariantOne.Geometry.SuspendedPairingNaturality as Nat
import HopfInvariantOne.Geometry.LoopMappingPairing as Pair
module At {A B C E : Pointed₀} (μ : Susp∙ (A ⋀ B) →∙ C) (k : C →∙ E) where
  private
    ν = k ∘∙ μ
    sq : k ∘∙ μ ≡ ν ∘∙ suspFun∙ ((idfun∙ A ⋀→∙ idfun∙ B) .fst)
    sq = sym (∘∙-idˡ ν) ∙ cong (ν ∘∙_) (sym (susp-identity (A ⋀∙ B))
      ∙ cong (λ z → suspFun∙ (z .fst)) (sym (⋀→∙-idfun {A = A} {B = B})))
  abstract
    post : (p q : ℕ) (x : πAb p A .fst) (y : πAb q B .fst)
      → πAbMap ((3 + p) + q) k .fst (Pair.Suspended.pairing p q μ x y) ≡ Pair.Suspended.pairing p q ν x y
    post p q x y = Nat.Construction.pair-natural (idfun∙ A) (idfun∙ B) k μ ν sq p q x y
      ∙ cong₂ (Pair.Suspended.pairing p q ν) (map-identity-point p A x) (map-identity-point q B y)
