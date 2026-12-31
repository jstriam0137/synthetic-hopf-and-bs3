{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StableReductionChart where

-- Stable mod-two cohomology on K(ℤ,n) is generated through
-- reduction. Pullback by the integral Bockstein is injective,
-- since doubling acts trivially on stable binary classes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
import Cubical.Algebra.Group.MorphismProperties as Morph
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import LoopFiberBoundary using (proj)
import StableFiberCohomology as LES
open IsGroupHom

H : (n : ℕ) {A B : Pointed₀} → (A →∙ B) → AbGroupHom (coHomRedGr n ℤ/2 B) (coHomRedGr n ℤ/2 A)
H n = coHomHom∙ n

module Equiv (n : ℕ) {A B : Pointed₀} (e : A ≃∙ B) where
  private module F = Exact.Functor ℤ/2 n using (compose; homotopy; identity)
  g = ≃∙map e
  f = ≃∙map (invEquiv∙ e)

  abstract
    reads : (x : coHomRed n ℤ/2 B) → coHomFun∙ n f (coHomFun∙ n g x) ≡ x
    reads x = F.compose f g x ∙ F.homotopy _ (idfun∙ B) (secEq (fst e)) x ∙ F.identity B x

    mono : isInjective (H n g)
    mono x u = sym (reads x) ∙ cong (coHomFun∙ n f) u ∙ pres1 (snd (H n f))

    onto : isSurjective (H n g)
    onto x = T.∣ coHomFun∙ n f x , F.compose g f x ∙ F.homotopy _ (idfun∙ A) (retEq (fst e)) x ∙ F.identity A x ∣₁

module Range (d k : ℕ) (bound : suc d ≤ suc k + suc k)
  {A B : Pointed₀} (f : A →∙ B) (a : isConnected (2 + k) (typ A)) (b : isConnected (3 + k) (typ B)) where
  private
    module L = LES.At k f a b
    module R = L.Range ℤ/2 d bound

  abstract
    injects : ((x : coHomRed (suc d) ℤ/2 B) → coHomFun∙ (suc d) f x ≡ 0ₕ∙ _) →
      isInjective (H (suc d) (proj f))
    injects zero x h = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
      ∙ sym (R.High.restrict v) ∙ zero (R.High.down v) })
      (R.High.X.kernel-to-image x h)

    onto : isInjective (H (suc d) f) → isSurjective (H d (proj f))
    onto mono x = R.D.kernel-connecting-image-restriction x
      (sym (R.boundary x) ∙ cong R.High.pull (mono _ (R.kernel x)) ∙ pres1 (snd R.High.iso))

module Convert (d : ℕ) {A B C D : Pointed₀} (f : A →∙ B) (g : B ≃∙ C) (h : D ≃∙ A) where
  private module F = Exact.Functor ℤ/2 d using (compose)
  abstract
    mono : isInjective (H d f) → isInjective (H d ((≃∙map g ∘∙ f) ∘∙ ≃∙map h))
    mono via x e = Equiv.mono d g x (via _ (Equiv.mono d h _
      (cong (coHomFun∙ d (≃∙map h)) (F.compose f (≃∙map g) x)
        ∙ F.compose (≃∙map h) (≃∙map g ∘∙ f) x ∙ e)))

module Replace (d : ℕ) {A B D : Pointed₀} (f : A →∙ B) (h : D ≃∙ A) where
  private module F = Exact.Functor ℤ/2 d using (compose)
  abstract
    onto : isSurjective (H d f) → isSurjective (H d (f ∘∙ ≃∙map h))
    onto via x = T.rec T.squash₁ (λ { (y , p) → T.map
      (λ { (z , q) → z , sym (F.compose (≃∙map h) f z) ∙ cong (coHomFun∙ d (≃∙map h)) q ∙ p })
      (via y) }) (Equiv.onto d h x)

module Image (k d : ℕ) (bound : suc d ≤ suc k + suc k)
  {A B Z : Pointed₀} (β : A →∙ B) (e : Z ≃∙ fiber∙ β) (s : Z →∙ A)
  (a : isConnected (2 + k) (typ A)) (b : isConnected (3 + k) (typ B)) where
  private module N = Range d k bound β a b using (onto)

  abstract
    surject : isInjective (H (suc d) β) → T.∥ proj β ∘∙ ≃∙map e ≡ s ∥₁ →
      isSurjective (H d s)
    surject h = T.rec (Morph.isPropIsSurjective _)
      (λ p → subst (λ u → isSurjective (H d u)) p
        (Replace.onto d (proj β) e (N.onto h)))
