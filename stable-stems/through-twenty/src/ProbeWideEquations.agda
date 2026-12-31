{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeWideEquations where

-- Two extra constraints in degrees 63 and 64 leave the two low tests intact.
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import TowerProbeEquations using (module I; module C)
open import TowerProbe using (G; v; w; x)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import ProbeComparisonProduct using (_∧c_; below)
open import ProbeComparisonRange using (source)
open import ProbeTargetCover using (connected)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import TwentyRelativeDomain using (add)
import ProbeWideKernel
import ProbeWideDetection
import ProbeSixthRow
import StableFiberPullback

Tgt = Product∙ (K 63) (K 64)
aux : G →∙ K 60
aux = add 60 (Sq⁺∙ 59 1 ∘∙ (Sq⁺∙ 51 8 ∘∙ v)) TowerProbeEquations.m
equation : G →∙ K 63
equation = add 63 (Sq⁺∙ 61 2 ∘∙ w) (Sq⁺∙ 55 8 ∘∙ (Sq⁺∙ 51 4 ∘∙ x))
extra : G →∙ Tgt
extra = (λ z → fst equation z , fst (Sq⁺∙ 60 4 ∘∙ aux) z)
      , (λ i → snd equation i , snd (Sq⁺∙ 60 4 ∘∙ aux) i)
abstract
  aux-class : ∣ aux ∣₂ ≡ C.augmented
  aux-class = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)
  equation-class : ∣ equation ∣₂ ≡ C.seventh
  equation-class = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
  con : isConnected 64 (typ Tgt)
  con = isConnectedEM 63 ∧c isConnectedSubtr 64 1 (isConnectedEM 64)

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  module A = ProbeWideKernel.On c e using (f; U; to-G; low; high)
  q = extra ∘∙ A.to-G
  U = fiber∙ q
  π : U →∙ A.U
  π = fst , refl
  to-G = A.to-G ∘∙ π
  pull : (d : ℕ) → fst (H G d) → fst (H U d)
  pull d = coHomFun∙ d to-G
  M = pull 60 C.augmented
  private
    module F (d : ℕ) = Functor ℤ/2 d
    Tgt′ = isConnectedSubtr 43 21 con
    src = StableFiberPullback.At.connected 40 A.f source (isConnectedSubtr 43 13 connected) ℤ/2

    small : (d k : ℕ) → k + (2 + d) ≡ 64 → isProp (fst (H Tgt d))
    small d k b u v = below Tgt d t u ∙ sym (below Tgt d t v)
      where t = isConnectedSubtr (2 + d) k (subst (λ n → isConnected n (typ Tgt)) (sym b) con)

    abstract
      onto : isSurjective (coHomHom∙ {G = ℤ/2} 60 π)
      onto = StableFiberPullback.At.Range.low 40 q src Tgt′ ℤ/2 60 (21 , refl) (small 61 1 refl)
      test1 : (a : fst (H A.U 60)) → SqRed⁺ 60 1 (coHomFun∙ 60 π a) ≡ 0ₕ∙ 61 → SqRed⁺ 60 1 a ≡ 0ₕ∙ 61
      test1 a p = StableFiberPullback.At.Range.mono 40 q src Tgt′ ℤ/2 61 (20 , refl)
        (small 61 1 refl) _ (SqRed⁺-natural 60 1 π a ∙ p)
      test2 : (a : fst (H A.U 60)) → SqRed⁺ 60 2 (coHomFun∙ 60 π a) ≡ 0ₕ∙ 62 → SqRed⁺ 60 2 a ≡ 0ₕ∙ 62
      test2 a p = StableFiberPullback.At.Range.mono 40 q src Tgt′ ℤ/2 62 (19 , refl)
        (small 62 0 refl) _ (SqRed⁺-natural 60 2 π a ∙ p)

  abstract
    trivial : (a : fst (H U 60)) → SqRed⁺ 60 1 a ≡ 0ₕ∙ 61 → SqRed⁺ 60 2 a ≡ 0ₕ∙ 62 → a ≡ 0ₕ∙ 60
    trivial a p r = T.rec (ST.squash₂ _ _) (λ { (z , h) → sym h
      ∙ cong (coHomFun∙ 60 π) (ProbeWideDetection.On.trivial c e z
        (test1 z (cong (SqRed⁺ 60 1) h ∙ p)) (test2 z (cong (SqRed⁺ 60 2) h ∙ r)))
      ∙ pres1 (snd (coHomHom∙ 60 π)) }) (onto a)

    low : pull 55 C.h ≡ 0ₕ∙ 55
    low = sym (F.compose 55 π A.to-G C.h) ∙ cong (coHomFun∙ 55 π) A.low ∙ pres1 (snd (coHomHom∙ 55 π))
    high : pull 64 C.eighth ≡ 0ₕ∙ 64
    high = sym (F.compose 64 π A.to-G C.eighth) ∙ cong (coHomFun∙ 64 π) A.high ∙ pres1 (snd (coHomHom∙ 64 π))

    zero-seventh : pull 63 C.seventh ≡ 0ₕ∙ 63
    zero-seventh = cong (pull 63) (sym equation-class) ∙ cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) (funExt λ y → cong fst (snd y)))

    zero-fourth : SqRed⁺ 60 4 M ≡ 0ₕ∙ 64
    zero-fourth = cong (λ z → SqRed⁺ 60 4 (pull 60 z)) (sym aux-class) ∙ cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) (funExt λ y → cong snd (snd y)))

    second : SqRed⁺ 60 2 M ≡ 0ₕ∙ 62
    second = sym (SqRed⁺-natural 60 2 to-G C.augmented) ∙ cong (pull 62) ProbeSixthRow.second
      ∙ SqRed⁺-natural 55 7 to-G C.h ∙ cong (SqRed⁺ 55 7) low ∙ pres1 (snd (SqRed⁺Hom {A = U} 55 7))

    top : SqRed⁺ 61 2 (SqRed⁺ 60 1 M) ≡ pull 63 C.a
    top = sym (SqRed⁺-natural 61 2 to-G (SqRed⁺ 60 1 C.augmented)
      ∙ cong (SqRed⁺ 61 2) (SqRed⁺-natural 60 1 to-G C.augmented))
      ∙ cong (λ z → pull 63 (SqRed⁺ 61 2 z)) ProbeSixthRow.first
