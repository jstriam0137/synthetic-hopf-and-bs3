{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeIntegralLoopClasses where

-- The first three changes of an integral comparison are multiples
-- of the indicated squares. Words ending in Sq¹ vanish on reductions.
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
open import Cubical.Data.Sum.Base using (inr)
open import ProbeComparisonRanks using (Line; module Span)
open import TowerProbeComparison using (module I)
open import SteenrodCoefficient using (module Window)
import SingleEMBasis
import StableReduction

s = ∣ I.s ∣₂
private
  abstract
    closed : SqRed⁺ 47 1 s ≡ 0ₕ∙ 48
    closed = I.gap (Sq⁺∙ 47 1 ∘∙ I.s)

module Degree50 where
  word = SqRed⁺ 47 3 s
  private
    module low₀ = Window 46 3 using (all; on-point; u)
    module R = StableReduction.At 45 50 (41 , refl) (41 , refl) using (generates)
    P : Subspace (H I.Z 50)
    P = record { has = Line word ; prop = λ _ → T.squash₁ ; base = Span.zero word ; add = Span.plus word }
    A = pull P (coHomHom∙ 50 I.s)
    abstract
      vanishes : has P (SqRed⁺ 48 2 (SqRed⁺ 47 1 s))
      vanishes = subst (has P) (sym (cong (SqRed⁺ 48 2) closed ∙ pres1 (snd (SqRed⁺Hom 48 2)))) (base P)
      low : (x : fst (H (K 47) 50)) → has P (coHomFun∙ 50 I.s x)
      low = low₀.all (SingleEMBasis.Window.generate 46 3 (43 , refl))
        (has A) (prop A) (base A) (add A)
        (subst (has P) (sym
           (cong (coHomFun∙ 50 I.s) (sym (low₀.on-point (2 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 48 2 (SqRed⁺ 47 1 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 50) refl))) vanishes ,
         subst (has P) (sym
           (cong (coHomFun∙ 50 I.s) (sym (low₀.on-point (3 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 47 3 low₀.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 50) refl))) T.∣ inr refl ∣₁ , tt)

  abstract
    all : (x : fst (H I.Z 50)) → Line word x
    all x = T.rec T.squash₁ (λ { (v , e) → subst (Line word) e (low v) }) (R.generates x)

module Degree51 where
  word = SqRed⁺ 47 4 s
  private
    module low₀ = Window 46 4 using (all; on-point; u)
    module R = StableReduction.At 45 51 (40 , refl) (40 , refl) using (generates)
    P : Subspace (H I.Z 51)
    P = record { has = Line word ; prop = λ _ → T.squash₁ ; base = Span.zero word ; add = Span.plus word }
    A = pull P (coHomHom∙ 51 I.s)
    abstract
      vanishes : has P (SqRed⁺ 48 3 (SqRed⁺ 47 1 s))
      vanishes = subst (has P) (sym (cong (SqRed⁺ 48 3) closed ∙ pres1 (snd (SqRed⁺Hom 48 3)))) (base P)
      low : (x : fst (H (K 47) 51)) → has P (coHomFun∙ 51 I.s x)
      low = low₀.all (SingleEMBasis.Window.generate 46 4 (42 , refl))
        (has A) (prop A) (base A) (add A)
        (subst (has P) (sym
           (cong (coHomFun∙ 51 I.s) (sym (low₀.on-point (3 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 48 3 (SqRed⁺ 47 1 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))) vanishes ,
         subst (has P) (sym
           (cong (coHomFun∙ 51 I.s) (sym (low₀.on-point (4 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 47 4 low₀.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))) T.∣ inr refl ∣₁ , tt)

  abstract
    all : (x : fst (H I.Z 51)) → Line word x
    all x = T.rec T.squash₁ (λ { (v , e) → subst (Line word) e (low v) }) (R.generates x)

module Degree52 where
  word = SqRed⁺ 47 5 s
  private
    module low₀ = Window 46 5 using (all; on-point; u)
    module R = StableReduction.At 45 52 (39 , refl) (39 , refl) using (generates)
    P : Subspace (H I.Z 52)
    P = record { has = Line word ; prop = λ _ → T.squash₁ ; base = Span.zero word ; add = Span.plus word }
    A = pull P (coHomHom∙ 52 I.s)
    abstract
      vanishes : has P (SqRed⁺ 48 4 (SqRed⁺ 47 1 s))
      vanishes = subst (has P) (sym (cong (SqRed⁺ 48 4) closed ∙ pres1 (snd (SqRed⁺Hom 48 4)))) (base P)
      low : (x : fst (H (K 47) 52)) → has P (coHomFun∙ 52 I.s x)
      low = low₀.all (SingleEMBasis.Window.generate 46 5 (41 , refl))
        (has A) (prop A) (base A) (add A)
        (subst (has P) (sym
           (cong (coHomFun∙ 52 I.s) (sym (low₀.on-point (4 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 48 4 (SqRed⁺ 47 1 low₀.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl))) vanishes ,
         subst (has P) (sym
           (cong (coHomFun∙ 52 I.s) (sym (low₀.on-point (5 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 47 5 low₀.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl))) T.∣ inr refl ∣₁ , tt)

  abstract
    all : (x : fst (H I.Z 52)) → Line word x
    all x = T.rec T.squash₁ (λ { (v , e) → subst (Line word) e (low v) }) (R.generates x)
