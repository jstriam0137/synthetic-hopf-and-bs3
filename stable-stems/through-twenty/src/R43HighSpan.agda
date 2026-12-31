{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43HighSpan where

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

import SphereReductionDomain
module I = SphereReductionDomain.At 51
open import SteenrodCoefficient using (module Window)
import SingleEMBasis
import StableReduction

s = ∣ I.s ∣₂
private
  abstract
    closed : SqRed⁺ 52 1 s ≡ 0ₕ∙ 53
    closed = I.gap (Sq⁺∙ 52 1 ∘∙ I.s)

module Degree58 (P : Subspace (H I.Z 58))
    (a : has P (SqRed⁺ 52 6 s)) (b : has P (SqRed⁺ 54 4 (SqRed⁺ 52 2 s))) where
  private
    module low₀ = Window 51 6 using (all; on-point; u)
    module R = StableReduction.At 50 58 (43 , refl) (43 , refl) using (generates)
    A = pull P (coHomHom∙ 58 I.s)
    abstract
      zero5 : has P (SqRed⁺ 53 5 (SqRed⁺ 52 1 s))
      zero5 = subst (has P) (sym (cong (SqRed⁺ 53 5) closed ∙ pres1 (snd (SqRed⁺Hom 53 5)))) (base P)

      low : (x : fst (H (K 52) 58)) → has P (coHomFun∙ 58 I.s x)
      low = low₀.all (SingleEMBasis.Window.generate 51 6 (45 , refl))
        (has A) (prop A) (base A) (add A)
        (subst (has P) (sym
           (cong (coHomFun∙ 58 I.s) (sym (low₀.on-point (4 ∷ 2 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 54 4 (SqRed⁺ 52 2 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl))) b ,
         subst (has P) (sym
           (cong (coHomFun∙ 58 I.s) (sym (low₀.on-point (5 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 53 5 (SqRed⁺ 52 1 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl))) zero5 ,
         subst (has P) (sym
           (cong (coHomFun∙ 58 I.s) (sym (low₀.on-point (6 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 52 6 low₀.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl))) a , tt)

  abstract
    all : (x : fst (H I.Z 58)) → has P x
    all x = T.rec (prop P x) (λ { (v , e) → subst (has P) e (low v) }) (R.generates x)

module Degree59 (P : Subspace (H I.Z 59))
    (a : has P (SqRed⁺ 52 7 s)) (b : has P (SqRed⁺ 54 5 (SqRed⁺ 52 2 s))) where
  private
    module low₀ = Window 51 7 using (all; on-point; u)
    module R = StableReduction.At 50 59 (42 , refl) (42 , refl) using (generates)
    A = pull P (coHomHom∙ 59 I.s)
    abstract
      zero4 : has P (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 s)))
      zero4 = subst (has P) (sym (cong (SqRed⁺ 55 4) (cong (SqRed⁺ 53 2) closed ∙ pres1 (snd (SqRed⁺Hom 53 2)))
        ∙ pres1 (snd (SqRed⁺Hom 55 4)))) (base P)
      zero6 : has P (SqRed⁺ 53 6 (SqRed⁺ 52 1 s))
      zero6 = subst (has P) (sym (cong (SqRed⁺ 53 6) closed ∙ pres1 (snd (SqRed⁺Hom 53 6)))) (base P)

      low : (x : fst (H (K 52) 59)) → has P (coHomFun∙ 59 I.s x)
      low = low₀.all (SingleEMBasis.Window.generate 51 7 (44 , refl))
        (has A) (prop A) (base A) (add A)
        (subst (has P) (sym
           (cong (coHomFun∙ 59 I.s) (sym (low₀.on-point (4 ∷ 2 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 low₀.u))))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))) zero4 ,
         subst (has P) (sym
           (cong (coHomFun∙ 59 I.s) (sym (low₀.on-point (5 ∷ 2 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 54 5 (SqRed⁺ 52 2 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))) b ,
         subst (has P) (sym
           (cong (coHomFun∙ 59 I.s) (sym (low₀.on-point (6 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 53 6 (SqRed⁺ 52 1 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))) zero6 ,
         subst (has P) (sym
           (cong (coHomFun∙ 59 I.s) (sym (low₀.on-point (7 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 52 7 low₀.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))) a , tt)

  abstract
    all : (x : fst (H I.Z 59)) → has P x
    all x = T.rec (prop P x) (λ { (v , e) → subst (has P) e (low v) }) (R.generates x)
