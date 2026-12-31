{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43IntegralSpan where

-- In degrees six and seven above a stable integral fundamental
-- class there are two generators each. All words with a terminal
-- first square vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import BinarySubspace
open IsGroupHom

open import TowerProbeComparison using (module I)
open import SteenrodCoefficient using (module Window)
import SingleEMBasis
import StableReduction

s = ∣ I.s ∣₂
private
  abstract
    closed : SqRed⁺ 47 1 s ≡ 0ₕ∙ 48
    closed = I.gap (Sq⁺∙ 47 1 ∘∙ I.s)

module Degree53 (P : Subspace (H I.Z 53))
    (a : has P (SqRed⁺ 47 6 s)) (b : has P (SqRed⁺ 49 4 (SqRed⁺ 47 2 s))) where
  private
    module low₀ = Window 46 6 using (all; on-point; u)
    module R = StableReduction.At 45 53 (38 , refl) (38 , refl) using (generates)
    A = pull P (coHomHom∙ 53 I.s)
    abstract
      zero5 : has P (SqRed⁺ 48 5 (SqRed⁺ 47 1 s))
      zero5 = subst (has P) (sym (cong (SqRed⁺ 48 5) closed ∙ pres1 (snd (SqRed⁺Hom 48 5)))) (base P)

      low : (x : fst (H (K 47) 53)) → has P (coHomFun∙ 53 I.s x)
      low = low₀.all (SingleEMBasis.Window.generate 46 6 (40 , refl))
        (has A) (prop A) (base A) (add A)
        (subst (has P) (sym
           (cong (coHomFun∙ 53 I.s) (sym (low₀.on-point (4 ∷ 2 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 49 4 (SqRed⁺ 47 2 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))) b ,
         subst (has P) (sym
           (cong (coHomFun∙ 53 I.s) (sym (low₀.on-point (5 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 48 5 (SqRed⁺ 47 1 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))) zero5 ,
         subst (has P) (sym
           (cong (coHomFun∙ 53 I.s) (sym (low₀.on-point (6 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 47 6 low₀.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))) a , tt)

  abstract
    all : (x : fst (H I.Z 53)) → has P x
    all x = T.rec (prop P x) (λ { (v , e) → subst (has P) e (low v) }) (R.generates x)

module Degree54 (P : Subspace (H I.Z 54))
    (a : has P (SqRed⁺ 47 7 s)) (b : has P (SqRed⁺ 49 5 (SqRed⁺ 47 2 s))) where
  private
    module low₀ = Window 46 7 using (all; on-point; u)
    module R = StableReduction.At 45 54 (37 , refl) (37 , refl) using (generates)
    A = pull P (coHomHom∙ 54 I.s)
    abstract
      zero4 : has P (SqRed⁺ 50 4 (SqRed⁺ 48 2 (SqRed⁺ 47 1 s)))
      zero4 = subst (has P) (sym (cong (SqRed⁺ 50 4) (cong (SqRed⁺ 48 2) closed ∙ pres1 (snd (SqRed⁺Hom 48 2)))
        ∙ pres1 (snd (SqRed⁺Hom 50 4)))) (base P)
      zero6 : has P (SqRed⁺ 48 6 (SqRed⁺ 47 1 s))
      zero6 = subst (has P) (sym (cong (SqRed⁺ 48 6) closed ∙ pres1 (snd (SqRed⁺Hom 48 6)))) (base P)

      low : (x : fst (H (K 47) 54)) → has P (coHomFun∙ 54 I.s x)
      low = low₀.all (SingleEMBasis.Window.generate 46 7 (39 , refl))
        (has A) (prop A) (base A) (add A)
        (subst (has P) (sym
           (cong (coHomFun∙ 54 I.s) (sym (low₀.on-point (4 ∷ 2 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 50 4 (SqRed⁺ 48 2 (SqRed⁺ 47 1 low₀.u))))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl))) zero4 ,
         subst (has P) (sym
           (cong (coHomFun∙ 54 I.s) (sym (low₀.on-point (5 ∷ 2 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 49 5 (SqRed⁺ 47 2 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl))) b ,
         subst (has P) (sym
           (cong (coHomFun∙ 54 I.s) (sym (low₀.on-point (6 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 48 6 (SqRed⁺ 47 1 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl))) zero6 ,
         subst (has P) (sym
           (cong (coHomFun∙ 54 I.s) (sym (low₀.on-point (7 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 47 7 low₀.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl))) a , tt)

  abstract
    all : (x : fst (H I.Z 54)) → has P x
    all x = T.rec (prop P x) (λ { (v , e) → subst (has P) e (low v) }) (R.generates x)
