{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.SuspendedPairingTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-idfun)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-identity-point)
import HopfInvariantOne.Geometry.LoopMappingPairing as Pair
import HopfInvariantOne.Geometry.SuspendedPairingNaturality as N

private variable ℓ : Level
susp-identity : (A : Pointed ℓ) → suspFun∙ (idfun (typ A)) ≡ idfun∙ (Susp∙ (typ A))
susp-identity A = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)
  where
  open import Cubical.Foundations.Function using (idfun)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Susp.Base using (north; south; merid)

module Construction {ℓ : Level} (A B A' B' C C' : Pointed ℓ)
  (a : A →∙ A') (b : B →∙ B') (c : C →∙ C') (μ : Susp∙ (A' ⋀ B') →∙ C) where
  sub = suspFun∙ ((a ⋀→∙ b) .fst)
  intermediate = μ ∘∙ sub
  transported = c ∘∙ intermediate

  private
    pre-square : idfun∙ C ∘∙ intermediate ≡ μ ∘∙ sub
    pre-square = ∘∙-idʳ intermediate

    post-square : c ∘∙ intermediate ≡ transported ∘∙ suspFun∙ ((idfun∙ A ⋀→∙ idfun∙ B) .fst)
    post-square = sym (∘∙-idˡ transported)
      ∙ cong (transported ∘∙_) (sym (susp-identity (A ⋀∙ B))
        ∙ cong (λ k → suspFun∙ (k .fst)) (sym (⋀→∙-idfun {A = A} {B = B})))

  abstract
    computes : (p q : ℕ) (x : πAb p A .fst) (y : πAb q B .fst)
      → Pair.Suspended.pairing {A = A} {B = B} p q transported x y
        ≡ πAbMap ((3 + p) + q) c .fst
            (Pair.Suspended.pairing {A = A'} {B = B'} p q μ (πAbMap p a .fst x) (πAbMap q b .fst y))
    computes p q x y = sym (cong₂ (Pair.Suspended.pairing {A = A} {B = B} p q transported)
        (map-identity-point p A x) (map-identity-point q B y))
      ∙ sym (N.Construction.pair-natural (idfun∙ A) (idfun∙ B) c intermediate transported post-square p q x y)
      ∙ cong (πAbMap ((3 + p) + q) c .fst)
          (sym (map-identity-point ((3 + p) + q) C (Pair.Suspended.pairing {A = A} {B = B} p q intermediate x y))
            ∙ N.Construction.pair-natural a b (idfun∙ C) intermediate μ pre-square p q x y)
