{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StableBinaryProjectionSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; isoFunInjective)
open import Cubical.Foundations.HLevels using (isOfHLevelPath; isSet×)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ⋁↪)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun; isConnectedFun≤)
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergSteenrod using (module coHomTheory)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (satisfies-ES)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙; left-inclusion; right-inclusion)
import HopfInvariantOne.Geometry.ConnectedCohomologyInjective as Range
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module At (G : AbGroup ℓ-zero) (d k : ℕ) (bound : suc d ≤ suc k + suc k)
  (A B : Pointed₀) (ca : isConnected (2 + k) (typ A)) (cb : isConnected (2 + k) (typ B)) where
  P = Product∙ A B
  L = left-inclusion A B
  R = right-inclusion A B
  p : P →∙ A
  p = fst , refl
  q : P →∙ B
  q = snd , refl
  H : Pointed₀ → AbGroup ℓ-zero
  H T = coHomRedGr d G T
  private
    module X (T : Pointed₀) = AbGroupStr (H T .snd)
    module F = Exact.Functor G d using (compose; homotopy; identity; constant)
    wedge : (A ⋁∙ₗ B) →∙ P
    wedge = ⋁↪ , refl
    conn : isConnectedFun (suc d) (wedge .fst)
    conn = isConnectedFun≤ (suc d) (suc k + suc k) (wedge .fst) bound (isConnected⋁↪ {A = A} {B = B} ca cb)
    binary = coHomTheory.BinaryWedge (satisfies-ES G) (pos d) {A = A} {B = B} .fst
  restrict : H P .fst → H A .fst × H B .fst
  restrict x = coHomFun∙ d L x , coHomFun∙ d R x
  private
    on-wedge : (x : H P .fst) → binary .fst (coHomFun∙ d wedge x) ≡ restrict x
    on-wedge = ST.elim (λ _ → isOfHLevelPath 2 (isSet× ST.squash₂ ST.squash₂) _ _)
      (λ h → ΣPathP (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl) ,
        cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl)))
  abstract
    injective : (x y : H P .fst) → restrict x ≡ restrict y → x ≡ y
    injective x y eq = Range.At.faithful G d wedge conn x y (isoFunInjective (equivToIso binary) _ _
      (on-wedge x ∙ eq ∙ sym (on-wedge y)))
  synthesize : H A .fst × H B .fst → H P .fst
  synthesize (x , y) = X._+_ P (coHomFun∙ d p x) (coHomFun∙ d q y)
  private
    pp : ∀ x → coHomFun∙ d L (coHomFun∙ d p x) ≡ x
    pp x = F.compose L p x ∙ F.homotopy _ (idfun∙ A) (λ _ → refl) x ∙ F.identity A x
    pq : ∀ x → coHomFun∙ d R (coHomFun∙ d p x) ≡ X.0g B
    pq x = F.compose R p x ∙ F.homotopy _ (const∙ B A) (λ _ → refl) x ∙ F.constant B A x
    qp : ∀ y → coHomFun∙ d L (coHomFun∙ d q y) ≡ X.0g A
    qp y = F.compose L q y ∙ F.homotopy _ (const∙ A B) (λ _ → refl) y ∙ F.constant A B y
    qq : ∀ y → coHomFun∙ d R (coHomFun∙ d q y) ≡ y
    qq y = F.compose R q y ∙ F.homotopy _ (idfun∙ B) (λ _ → refl) y ∙ F.identity B y
  abstract
    split : ∀ v → restrict (synthesize v) ≡ v
    split (x , y) = ΣPathP (IsGroupHom.pres· (coHomHom∙ d L .snd) _ _ ∙ cong₂ (X._+_ A) (pp x) (qp y) ∙ X.+IdR A x ,
      IsGroupHom.pres· (coHomHom∙ d R .snd) _ _ ∙ cong₂ (X._+_ B) (pq x) (qq y) ∙ X.+IdL B y)
  equivalence : AbGroupEquiv (H P) (dirProdAb (H A) (H B))
  equivalence .fst = isoToEquiv (iso restrict synthesize split (λ x → injective _ x (split (restrict x))))
  equivalence .snd = makeIsGroupHom (λ x y → ΣPathP (IsGroupHom.pres· (coHomHom∙ d L .snd) x y , IsGroupHom.pres· (coHomHom∙ d R .snd) x y))
