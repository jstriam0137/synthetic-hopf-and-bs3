{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StablePrimitiveClass where

-- In the stable range every class on an H-space is primitive.
-- Consequently doubling a loop kills its binary cohomology pullback.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙; left-inclusion; right-inclusion; module Binary)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import LoopMultiple
open IsGroupHom

module Split (V : AbGroup ℓ-zero) (d n m : ℕ) {A B : Pointed₀}
  (a : isConnected (2 + n) (typ A)) (b : isConnected (2 + m) (typ B))
  (bound : 2 + d ≤ suc m + suc n) where
  module F = Exact.Functor V d
  private module U = Binary V d A B n m a b bound
  module H (X : Pointed₀) = AbGroupStr (snd (coHomRedGr d V X))
  D = Product∙ A B
  l = left-inclusion A B
  r = right-inclusion A B
  p : D →∙ A
  p = fst , refl
  q : D →∙ B
  q = snd , refl

  private
    abstract
      stays : {X : Pointed₀} (i : X →∙ D) (f : D →∙ X) → ((x : typ X) → fst f (fst i x) ≡ x) →
        (u : coHomRed d V X) → coHomFun∙ d i (coHomFun∙ d f u) ≡ u
      stays {X} i f e u = F.compose i f u ∙ F.homotopy _ (idfun∙ X) e u ∙ F.identity X u

      drops : {X Y : Pointed₀} (i : X →∙ D) (f : D →∙ Y) → ((x : typ X) → fst f (fst i x) ≡ pt Y) →
        (u : coHomRed d V Y) → coHomFun∙ d i (coHomFun∙ d f u) ≡ 0ₕ∙ d
      drops {X} {Y} i f e u = F.compose i f u ∙ F.homotopy _ (const∙ X Y) e u ∙ F.constant X Y u

  abstract
    combine : (u : coHomRed d V D) (x : coHomRed d V A) (y : coHomRed d V B) →
      coHomFun∙ d l u ≡ x → coHomFun∙ d r u ≡ y →
      u ≡ H._+_ D (coHomFun∙ d p x) (coHomFun∙ d q y)
    combine u x y left right = sym (retEq (fst U.equivalence) u) ∙ cong (invEq (fst U.equivalence))
      (ΣPathP (left ∙ sym (pres· (snd (coHomHom∙ d l)) _ _
        ∙ cong₂ (H._+_ A) (stays l p (λ _ → refl) x) (drops l q (λ _ → refl) y) ∙ H.+IdR A x) ,
        right ∙ sym (pres· (snd (coHomHom∙ d r)) _ _
        ∙ cong₂ (H._+_ B) (drops r p (λ _ → refl) x) (stays r q (λ _ → refl) y) ∙ H.+IdL B y)))
      ∙ retEq (fst U.equivalence) _

module On (V : AbGroup ℓ-zero) (d n : ℕ) (A : Pointed₀)
  (a : isConnected (2 + n) (typ A)) (bound : 2 + d ≤ suc n + suc n) where
  open Split V d n n a a bound

  abstract
    respects : (μ : D →∙ A) → ((x : typ A) → fst μ (x , pt A) ≡ x) →
      ((x : typ A) → fst μ (pt A , x) ≡ x) →
      (u : coHomRed d V A) →
      coHomFun∙ d μ u ≡ H._+_ D (coHomFun∙ d p u) (coHomFun∙ d q u)
    respects μ left right u = combine _ u u
      (F.compose l μ u ∙ F.homotopy _ (idfun∙ A) left u ∙ F.identity A u)
      (F.compose r μ u ∙ F.homotopy _ (idfun∙ A) right u ∙ F.identity A u)

module Loops (d n : ℕ) (A : Pointed₀)
  (a : isConnected (2 + n) (typ (Ω A))) (bound : 2 + d ≤ suc n + suc n) where
  L = Ω A
  open Split ℤ/2 d n n a a bound
  private module T = LoopMultiple.On A using (pow)

  private
    μ : D →∙ L
    μ = (λ x → fst x ∙ snd x) , sym (rUnit refl)
    Δ : L →∙ D
    Δ = (λ x → x , x) , refl
    abstract
      twice : (x : coHomRed d ℤ/2 L) → H._+_ L x x ≡ 0ₕ∙ d
      twice = ST.elim (λ _ → ST.isSetPathImplicit) (λ f →
        cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ s → +ₖ≡id-ℤ/2 d (fst f s))))

  abstract
    zero : (x : coHomRed d ℤ/2 L) → coHomFun∙ d (T.pow 2) x ≡ 0ₕ∙ d
    zero x = F.homotopy (T.pow 2) (μ ∘∙ Δ) (λ s → cong (s ∙_) (sym (rUnit s))) x
      ∙ sym (F.compose Δ μ x)
      ∙ cong (coHomFun∙ d Δ) (On.respects ℤ/2 d n L a bound μ (λ s → sym (rUnit s)) (λ s → sym (lUnit s)) x)
      ∙ pres· (snd (coHomHom∙ d Δ)) _ _
      ∙ cong₂ (H._+_ L) (F.compose Δ p x ∙ F.homotopy _ (idfun∙ L) (λ _ → refl) x ∙ F.identity L x) (F.compose Δ q x ∙ F.homotopy _ (idfun∙ L) (λ _ → refl) x ∙ F.identity L x)
      ∙ twice x
