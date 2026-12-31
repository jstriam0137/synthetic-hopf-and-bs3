{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeAxes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- The first coordinate vanishes after setting the auxiliary variable
-- to zero. The second lies in the span of Sq⁴x and Sq³ Sq¹v.
open import ProbeFreeDomain using (B; L; x; v; ix; iv; insert; module I; module Restricted)
open import ProbeLowWords using (u51)
open import ProbeLowWordsFour using (module Four)
open import ProbeLowRestrictions using (four-x)
open import BinarySubspace using (has)
import BinaryLineKernel

a : fst (H B 55)
a = SqRed⁺ 51 4 ∣ x ∣₂
b : fst (H B 55)
b = SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ v ∣₂)

private
  module A₅₃ = Restricted 53 (7 , refl) (47 , refl) using (determine)
  module A₅₅ = Restricted 55 (5 , refl) (45 , refl) using (determine)
  module V = AbGroupStr (snd (H B 55))
  module W = AbGroupStr (snd (H I.Z 55))
  module R = AbGroupStr (snd (H (K 51) 55))
  rx = coHomHom∙ {G = ℤ/2} 55 ix
  rv = coHomHom∙ {G = ℤ/2} 55 iv

  abstract
    right : fst rv b ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 u51)
    right = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)

    left : fst rx a ≡ SqRed⁺ 51 4 ∣ I.s ∣₂
    left = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)

    off-x : fst rx b ≡ W.0g
    off-x = SqRed⁺-natural 52 3 ix (SqRed⁺ 51 1 ∣ v ∣₂)
      ∙ cong (SqRed⁺ 52 3) (I.gap _) ∙ pres1 (snd (SqRed⁺Hom {A = I.Z} 52 3))

    off-v : fst rv a ≡ R.0g
    off-v = SqRed⁺-natural 51 4 iv ∣ x ∣₂ ∙ cong (SqRed⁺ 51 4)
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) (funExt λ _ → snd I.s)))
        ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 51 4))

    both-x : fst rx (a V.+ b) ≡ SqRed⁺ 51 4 ∣ I.s ∣₂
    both-x = pres· (snd rx) a b ∙ cong₂ W._+_ left off-x ∙ W.+IdR _

    both-v : fst rv (a V.+ b) ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 u51)
    both-v = pres· (snd rv) a b ∙ cong₂ R._+_ off-v right ∙ R.+IdL _

module Pull (U : Pointed₀) (h : U →∙ L) (c : fst (H U 55))
  (ua : coHomFun∙ 55 (insert ∘∙ h) a ≡ c)
  (ub : coHomFun∙ 55 (insert ∘∙ h) b ≡ c) where
  module T₀ = BinaryLineKernel.At (H U 55) (At.red-two U 55) c
  private
    u = coHomHom∙ {G = ℤ/2} 55 (insert ∘∙ h)

    abstract
      read : (p q : fst (H B 55)) → fst rx p ≡ fst rx q → fst rv p ≡ fst rv q → fst u p ≡ fst u q
      read p q i j = sym (Functor.compose ℤ/2 55 h insert p)
        ∙ cong (coHomFun∙ 55 h) (A₅₅.determine p q i j) ∙ Functor.compose ℤ/2 55 h insert q

  abstract
    zero-on : (p : fst (H B 53)) →
      coHomFun∙ 53 ix p ≡ 0ₕ∙ 53 → coHomFun∙ 53 iv p ≡ 0ₕ∙ 53 → coHomFun∙ 53 (insert ∘∙ h) p ≡ 0ₕ∙ 53
    zero-on p i j = sym (Functor.compose ℤ/2 53 h insert p)
      ∙ cong (coHomFun∙ 53 h) (A₅₃.determine p (0ₕ∙ 53)
        (i ∙ sym (pres1 (snd (coHomHom∙ {G = ℤ/2} 53 ix))))
        (j ∙ sym (pres1 (snd (coHomHom∙ {G = ℤ/2} 53 iv)))))
      ∙ Functor.compose ℤ/2 53 h insert (0ₕ∙ 53) ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 53 (insert ∘∙ h)))

    line : (q : fst (H B 55)) → has Four.B.line (fst rv q) → has T₀.line (fst u q)
    line q e = T.rec2 T.squash₁ (λ where
      (inl i) (inl j) → T.∣ inl (read q V.0g (i ∙ sym (pres1 (snd rx))) (j ∙ sym (pres1 (snd rv)))
        ∙ pres1 (snd u)) ∣₁
      (inl i) (inr j) → T.∣ inr (read q b (i ∙ sym off-x) (j ∙ sym right) ∙ ub) ∣₁
      (inr i) (inl j) → T.∣ inr (read q a (i ∙ sym left) (j ∙ sym off-v) ∙ ua) ∣₁
      (inr i) (inr j) → T.∣ inl (read q (a V.+ b) (i ∙ sym both-x) (j ∙ sym both-v) ∙ pres· (snd u) a b
        ∙ cong₂ (AbGroupStr._+_ (snd (H U 55))) ua ub ∙ At.red-two U 55 c) ∣₁) (four-x (fst rx q)) e
