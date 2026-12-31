{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BottomSphereRead where

-- Spherical pullbacks determine a bottom-dimensional cohomology class.
-- This form applies to any homogeneous target truncated in that degree.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; lUnit; rUnit; assoc)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (suc-≤-suc)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→const)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import HopfInvariantOne.Geometry.CofiberCounit using (adjoint-postcompose)
open import MarkedAdjointBoundary using (adj) renaming (zero to zero-adj)
import LoopFullyFaithful
open ST using (∣_∣₂)

module Over {X Y : Pointed₀} (f : X →∙ Y) where
  Vanishes : ℕ → Type
  Vanishes n = (a : S₊∙ (suc n) →∙ X) → ∣ f ∘∙ a ∣₂ ≡ ∣ const∙ _ _ ∣₂

  private
    circle : (pt X ≡ pt X) → S₊∙ 1 →∙ X
    fst (circle p) base = pt X
    fst (circle p) (loop i) = p i
    snd (circle p) = refl

    deduce : {A : Type} {x y : A} (p q : x ≡ y) → p ∙ sym q ≡ refl → p ≡ q
    deduce p q h = rUnit p ∙ cong (p ∙_) (sym (lCancel q))
      ∙ assoc p (sym q) q ∙ cong (_∙ q) h ∙ sym (lUnit q)

  abstract
    initial : isConnected 2 (typ X) → isHomogeneous Y → isOfHLevel 3 (typ Y) →
      Vanishes 0 → f ≡ const∙ _ _
    initial c u h test = →∙Homogeneous≡ u (funExt λ x → sym (equal x) ∙ snd f)
      where
      bottom : (p : pt X ≡ pt X) → cong (fst f) p ≡ refl
      bottom p = T.rec (h _ _ _ _) (λ r → subst (λ g → cong (fst g) loop ≡ refl)
        (sym r) refl) (Iso.fun ST.PathIdTrunc₀Iso (test (circle p)))
      equal : (x : typ X) → fst f (pt X) ≡ fst f x
      equal x = T.rec→Set (h _ _) (cong (fst f))
        (λ p q → deduce _ _ (sym (cong-∙ (fst f) p (sym q)) ∙ bottom (p ∙ sym q)))
        (Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1 c (pt X) x)))

    down : (n : ℕ) → Vanishes (suc n) → (a : S₊∙ (suc n) →∙ Ω X) →
      ∣ Ω→ f ∘∙ a ∣₂ ≡ ∣ const∙ _ _ ∣₂
    down n h a = cong ∣_∣₂ (sym (Iso.ret ΩSuspAdjointIso (Ω→ f ∘∙ a))
      ∙ cong adj (sym (adjoint-postcompose a f))) ∙ cong (ST.map adj) (h (Iso.fun ΩSuspAdjointIso a))
      ∙ cong ∣_∣₂ zero-adj

    reflect : (n : ℕ) (c : isConnected (3 + n) (typ X)) (h : isOfHLevel (4 + n) (typ Y)) →
      Ω→ f ≡ const∙ _ _ → f ≡ const∙ _ _
    reflect n c h p = sym (retEq e f) ∙ cong (invEq e) (p ∙ sym Ω→const) ∙ retEq e _
      where
      e : (X →∙ Y) ≃ (Ω X →∙ Ω Y)
      e = Ω→ , LoopFullyFaithful.For.loop n X c (4 + n) Y (suc-≤-suc (suc-≤-suc (suc-≤-suc (n , refl)))) h

abstract
  detect : (n : ℕ) {X Y : Pointed₀} (c : isConnected (2 + n) (typ X))
    (u : isHomogeneous Y) (h : isOfHLevel (3 + n) (typ Y))
    (f : X →∙ Y) → Over.Vanishes f n → f ≡ const∙ _ _
  detect zero c u h f = Over.initial f c u h
  detect (suc n) c u h f t = Over.reflect f n c h
    (detect n (isConnectedPath (2 + n) c _ _) (isHomogeneousPath _ _)
      (isOfHLevelPath' (3 + n) h _ _) (Ω→ f) (Over.down f n t))
