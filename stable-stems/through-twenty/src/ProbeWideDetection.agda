{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeWideDetection where

-- Detect Sq² Sq⁹v by its admissible word (10,1) before killing it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import SteenrodCoefficient using (module B)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import BinarySubspace as Sub
import SingleEMBasis

open import TowerProbeEquations using (target; module I; module C)
open import ProbeMiddleSpan using (span62)
open import TowerProbe using (G; iv)
open import BinarySubspace using (Subspace; has; add; prop; base)
import ProbeMiddleReadings as M
import ProbeSecondKernel as V
import ProbeThirdKernel as R

private
  module A = SingleEMBasis.Window using (extend)
  kill : (u : AbGroupHom (H target 62) Scalars) → Subspace (H target 62)
  has (kill u) x = fst u x ≡ false
  prop (kill u) x = B.is-set _ _
  base (kill u) = pres1 (snd u)
  add (kill u) x y a b = pres· (snd u) x y ∙ cong₂ B._+_ a b

open import ProbeAxesValues using (u₅₁)
open import ProbeEquationReadings using (module V)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import ProbeTargetCover using (connected)
open import ProbeComparisonRange using (source)
open import Cubical.Data.Bool using (true≢false)
import Cubical.Data.Empty as Empty
import ProbeWideKernel
import ProbePairWitness as Pair
import StableFiberPullback

private
  word : Word → Bool
  word (10 ∷ 1 ∷ []) = true
  word _ = false

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbeWideKernel.On c e using (f; U; p₀; to-G; ninth; reduce)
  private
    module J = M.Along.V62 c e (A.extend 50 11 (39 , refl)) word using (module S; on₅₂; on₇; row)

    module F = Functor ℤ/2 62 using (compose; homotopy)
    w = SqRed⁺ 60 2 Pair.a
    abstract
      misses : (x : fst (H target 62)) → fst J.row x ≡ false
      misses = span62 (kill J.row) J.on₅₂ J.on₇

      reads : fst J.S.χ (coHomFun∙ 62 iv w) ≡ true
      reads = cong (fst J.S.χ) (SqRed⁺-natural 60 2 iv Pair.a
        ∙ cong (SqRed⁺ 60 2) (SqRed⁺-natural 51 9 iv ∣ TowerProbe.v ∣₂
        ∙ cong (SqRed⁺ 51 9) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))))
        ∙ J.S.reads 12 (2 ∷ 9 ∷ []) (SqRed⁺ 60 2 (SqRed⁺ 51 9 u₅₁))
          (V.R.word-agrees 51 (2 ∷ 9 ∷ []) u₅₁) tt

      excludes : (x : fst (H target 62)) → coHomFun∙ 62 f x ≡ w → Empty.⊥
      excludes x r = true≢false (sym reads ∙ sym (cong (fst J.S.χ)
        (F.homotopy (f ∘∙ iv) (f ∘∙ iv) (λ _ → refl) x
          ∙ sym (F.compose iv f x) ∙ cong (coHomFun∙ 62 iv) r)) ∙ misses x)

  abstract
    live : SqRed⁺ 60 2 ninth ≡ 0ₕ∙ 62 → Empty.⊥
    live z = T.rec Empty.isProp⊥ (λ { (x , r) → excludes x r })
      (StableFiberPullback.At.Range.from-target 40 f source
        (isConnectedSubtr 43 13 connected) ℤ/2 62 (19 , refl) w
        (F.homotopy p₀ to-G (λ _ → refl) w ∙ SqRed⁺-natural 60 2 to-G Pair.a ∙ z))

    trivial : (x : fst (H U 60)) → SqRed⁺ 60 1 x ≡ 0ₕ∙ 61 → SqRed⁺ 60 2 x ≡ 0ₕ∙ 62 → x ≡ 0ₕ∙ 60
    trivial x u v = T.rec (ST.squash₂ _ _) (λ where
      (false , p) → p
      (true , p) → Empty.rec (live (cong (SqRed⁺ 60 2) (sym p) ∙ v))) (reduce x u v)
