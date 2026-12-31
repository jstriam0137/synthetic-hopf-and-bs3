{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeFourth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- Restrict the fourth row of the probe to the auxiliary variable
-- and to the genuine mod-two variable. They detect different squares.
open import ProbeFreeDomain using (B; x; v; z; iz; iv; module I)
open import ProbeFreeEntry using (row; row₄)
private
  module A = AbGroupStr (snd (H B 55))
  a = SqRed⁺ 51 4 ∣ x ∣₂
  b = SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ v ∣₂)
  c = SqRed⁺ 53 2 ∣ z ∣₂

module At-map (q : B →∙ K 55) (eq : ∣ q ∣₂ ≡ row 4) where
  private
    module Z = AbGroupStr (snd (H (K 53) 55))
    module V = AbGroupStr (snd (H (K 51) 55))
    r = coHomHom∙ {G = ℤ/2} 55 iz
    s = coHomHom∙ {G = ℤ/2} 55 iv
    abstract
      ax : {Y : Pointed₀} (j : Y →∙ B) → (∀ u → fst x (fst j u) ≡ pt (K 51)) →
        coHomFun∙ 55 j a ≡ 0ₕ∙ 55
      ax {Y} j t = SqRed⁺-natural 51 4 j ∣ x ∣₂
        ∙ cong (SqRed⁺ 51 4) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) (funExt t)))
        ∙ pres1 (snd (SqRed⁺Hom {A = Y} 51 4))
      bz : fst r b ≡ Z.0g
      bz = SqRed⁺-natural 52 3 iz (SqRed⁺ 51 1 ∣ v ∣₂)
        ∙ cong (SqRed⁺ 52 3) (SqRed⁺-natural 51 1 iz ∣ v ∣₂
          ∙ cong (SqRed⁺ 51 1) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))
          ∙ pres1 (snd (SqRed⁺Hom {A = K 53} 51 1)))
        ∙ pres1 (snd (SqRed⁺Hom {A = K 53} 52 3))
      cv : fst s c ≡ V.0g
      cv = SqRed⁺-natural 53 2 iv ∣ z ∣₂
        ∙ cong (SqRed⁺ 53 2) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))
        ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 53 2))

  abstract
    on-z : ∣ q ∘∙ iz ∣₂ ≡ SqRed⁺ 53 2 ∣ idfun∙ (K 53) ∣₂
    on-z = cong (fst r) (eq ∙ row₄)
      ∙ pres· (snd r) c (b A.+ a)
      ∙ cong (fst r c Z.+_) (pres· (snd r) b a ∙ cong₂ Z._+_ bz (ax iz (λ _ → snd I.s)) ∙ Z.+IdL _)
      ∙ Z.+IdR _ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
    on-v : ∣ q ∘∙ iv ∣₂ ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ idfun∙ (K 51) ∣₂)
    on-v = cong (fst s) (eq ∙ row₄) ∙ pres· (snd s) c (b A.+ a)
      ∙ cong₂ V._+_ cv (pres· (snd s) b a ∙ cong (fst s b V.+_) (ax iv (λ _ → snd I.s)) ∙ V.+IdR _)
      ∙ V.+IdL _ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
