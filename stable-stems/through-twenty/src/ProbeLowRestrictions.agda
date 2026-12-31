{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowRestrictions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; Sq⁺∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂; squash₂)
open IsGroupHom

-- Restricting to the integral and binary variables separates
-- all terms in degrees 53 and 55.
open import ProbeLowWords
open import ProbeLowWordsFour using (module Four; all₄)
open import SteenrodOnClasses using (first-word)
open import BinarySubspace using (has)
import BinaryLineKernel
import StableReduction
import IntegralFirstSquare
import SphereReductionDomain

module I = SphereReductionDomain.At 50
private module X = BinaryLineKernel.At (H I.Z 55) (At.red-two I.Z 55) (SqRed⁺ 51 4 ∣ I.s ∣₂)
private
  module A = At (K 50)
  module B = IntegralFirstSquare.Degree 48
  module R₁ = StableReduction.At 49 53 (46 , refl) (46 , refl) using (generates)
  module R₂ = StableReduction.At 49 55 (44 , refl) (44 , refl) using (generates)
  module T₁ = BinaryLineKernel.At (H I.Z 53) (At.red-two I.Z 53) (SqRed⁺ 51 2 ∣ I.s ∣₂)
    using (detects; line)
  module V = AbGroupStr (snd (H I.Z 55))
  s : AbGroupHom (H (K 51) 55) (H I.Z 55)
  s = coHomHom∙ 55 I.s
  test : {Y : Pointed₀} → AbGroupHom (H Y 53) (H Y 56)
  test {Y} = compGroupHom (SqRed⁺Hom {A = Y} 53 1) (SqRed⁺Hom {A = Y} 54 2)

  abstract
    reads : ∣ I.s ∘∙ B.β ∣₂ ≡ SqRed⁺ 50 1 u50
    reads = B.reads ∙ A.R.faithful 51 _ _
      (first-word {X = K 50} {n = 50} u50 ∙ sym (A.R.square 50 1 u50))

    before : (x : K 50 →∙ I.Z) → SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 ∣ I.s ∘∙ x ∣₂))
      ≡ coHomFun∙ 56 x (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 ∣ I.s ∣₂)))
    before x = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 56) refl)

    alive : ¬ (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 ∣ I.s ∣₂)) ≡ 0ₕ∙ 56)
    alive z = live₀ (cong (λ x → SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 x))) (sym reads)
      ∙ before B.β ∙ cong (coHomFun∙ 56 B.β) z
      ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 56 B.β)))

    axis : coHomFun∙ 53 I.s (SqRed⁺ 51 2 u51) ≡ SqRed⁺ 51 2 ∣ I.s ∣₂
    axis = SqRed⁺-natural 51 2 I.s u51 ∙ cong (SqRed⁺ 51 2) (cong ∣_∣₂ (∘∙-idʳ I.s))

    on-two : (x : fst (H (K 51) 53)) → has T₁.line (coHomFun∙ 53 I.s x)
    on-two x = T.rec T.squash₁ (λ where
      (inl z) → T.∣ inl (cong (coHomFun∙ 53 I.s) z ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 53 I.s))) ∣₁
      (inr z) → T.∣ inr (cong (coHomFun∙ 53 I.s) z ∙ axis) ∣₁) (cases₂ x)

    two : (y : fst (H I.Z 53)) → has T₁.line y
    two y = T.rec T.squash₁ (λ { (v , t) → subst (has T₁.line) t (on-two v) }) (R₁.generates y)

    first : (x : fst (H (K 51) 55)) → has Four.B.line x → fst s x ≡ V.0g
    first x = T.rec (squash₂ _ _) (λ where
      (inl p) → cong (fst s) p ∙ pres1 (snd s)
      (inr p) → cong (fst s) p ∙ SqRed⁺-natural 52 3 I.s (SqRed⁺ 51 1 u51)
        ∙ cong (SqRed⁺ 52 3) (I.gap ((Sq⁺∙ 51 1 ∘∙ idfun∙ (K 51)) ∘∙ I.s)) ∙ pres1 (snd (SqRed⁺Hom {A = I.Z} 52 3)))

    last : (x : fst (H (K 51) 55)) → has Four.C.line x → has X.line (fst s x)
    last x = T.rec T.squash₁ (λ where
      (inl p) → T.∣ inl (cong (fst s) p ∙ pres1 (snd s)) ∣₁
      (inr p) → T.∣ inr (cong (fst s) p ∙ SqRed⁺-natural 51 4 I.s u51 ∙ cong (SqRed⁺ 51 4) (cong ∣_∣₂ (∘∙-idʳ I.s))) ∣₁)

abstract
  detect-x : (x : fst (H I.Z 53)) → SqRed⁺ 54 2 (SqRed⁺ 53 1 x) ≡ 0ₕ∙ 56 → x ≡ 0ₕ∙ 53
  detect-x x = T₁.detects (test {I.Z}) alive x (two x)

  detect-v : (x : fst (H (K 51) 53)) → SqRed⁺ 54 2 (SqRed⁺ 53 1 x) ≡ 0ₕ∙ 56 → x ≡ 0ₕ∙ 53
  detect-v x = Two.detects (test {K 51}) live₁ x (cases₂ x)

  four-x : (x : fst (H I.Z 55)) → has X.line x
  four-x x = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁
    (λ { (y , z , p , q , e) → subst (has X.line)
      (sym (V.+IdL _) ∙ cong (V._+ fst s z) (sym (first y p)) ∙ sym (pres· (snd s) y z)
        ∙ cong (fst s) e ∙ t) (last z q) }) (all₄ v) }) (R₂.generates x)

-- The degree-53 class is determined by the single second square.
abstract
  two-x : (u : fst (H I.Z 53)) →
    T.∥ (u ≡ 0ₕ∙ 53) ⊎ (u ≡ SqRed⁺ 51 2 ∣ I.s ∣₂) ∥₁
  two-x = two
