{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeSuspendedReal where

-- The real projective comparison detects only Sq² Sq¹ on the middle
-- coordinate. We keep the actual nullhomotopy of Sq² at the input.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module PointedSquareSuspension where
  -- Iterate the pointed stability and instability homotopies without
  -- forgetting their null tracks.

  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order using (_<_)
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-cup-suspend)
  open import SuspendedProjectiveClass using (K; suspend-null; unstable)
  import ProbeSuspensionTracks as Lift
  import SuspendedUniversalClass

  module On (B : Pointed₀) where
    module L = SuspendedUniversalClass.From B
    up : (k n : ℕ) → (B →∙ K n) → L.U k →∙ K (k + n)
    up k n f = Lift.At.w B n f k

    private
      assoc : (k n i : ℕ) → (k + n) + i ≡ k + (n + i)
      assoc zero n i = refl
      assoc (suc k) n i = cong suc (assoc k n i)

    abstract
      stable : (k n i : ℕ) (u : B →∙ K n) →
        PathP (λ j → L.U k →∙ K (assoc k n i j))
          (Sq⁺∙ (k + n) i ∘∙ up k n u) (up k (n + i) (Sq⁺∙ n i ∘∙ u))
      stable zero n i u = refl
      stable (suc k) n i u = Sq⁺-cup-suspend (k + n) i (up k n u)
        ◁ λ j → cup-suspend (assoc k n i j) (stable k n i u j)

      vanishes : (k n i : ℕ) → n < i → (u : B →∙ K n) →
        Sq⁺∙ (k + n) i ∘∙ up k n u ≡ const∙ _ _
      vanishes zero n i e u = unstable n i e u
      vanishes (suc k) n i e u = Sq⁺-cup-suspend (k + n) i (up k n u)
        ∙ suspend-null (k + n + i) (vanishes k n i e u)

      twice : (u : B →∙ K 1) →
        Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ up 50 1 u)
          ≡ up 50 4 (Sq⁺∙ 2 2 ∘∙ (Sq⁺∙ 1 1 ∘∙ u))
      twice u = cong (Sq⁺∙ 52 2 ∘∙_) (stable 50 1 1 u)
        ∙ stable 50 2 2 (Sq⁺∙ 1 1 ∘∙ u)

open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
import ProbeRealAxis as R
import ProbeSuspensionTracks

module A = PointedSquareSuspension.On R.base
private module S = ProbeSuspensionTracks.At R.base 4 (Sq⁺∙ 2 2 ∘∙ (Sq⁺∙ 1 1 ∘∙ R.t)) using (value; w)
T = A.L.U 50
χ : AbGroupHom (H T 54) Scalars
χ = compGroupHom (A.L.down 50 4) R.χ

abstract
  v : T →∙ K 51
  v = A.up 50 1 R.t

  twice : Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ v) ≡ S.w 50
  twice = A.twice R.t

  square : Sq⁺∙ 51 2 ∘∙ v ≡ const∙ _ _
  square = A.vanishes 50 1 2 ≤-refl R.t

  cube : Sq⁺∙ 51 3 ∘∙ v ≡ const∙ _ _
  cube = A.vanishes 50 1 3 (1 , refl) R.t

ψ : AbGroupHom (H (K 51) 54) Scalars
ψ = compGroupHom (coHomHom∙ 54 v) χ
ι = ∣ idfun∙ (K 51) ∣₂

abstract
  three : fst ψ (SqRed⁺ 51 3 ι) ≡ false
  three = cong (fst χ) (cong ∣_∣₂ (cong (_∘∙ v) (∘∙-idˡ (Sq⁺∙ 51 3)) ∙ cube)) ∙ IsGroupHom.pres1 (snd χ)

  two-one : fst ψ (SqRed⁺ 52 2 (SqRed⁺ 51 1 ι)) ≡ true
  two-one = cong (fst χ) (cong ∣_∣₂ (∘∙-assoc (Sq⁺∙ 52 2) (Sq⁺∙ 51 1 ∘∙ idfun∙ _) v
    ∙ cong (Sq⁺∙ 52 2 ∘∙_) (cong (_∘∙ v) (∘∙-idˡ (Sq⁺∙ 51 1))) ∙ twice)
    ∙ S.value 50) ∙ cong (fst R.χ) (A.L.retract 50 4 (SqRed⁺ 2 2 (SqRed⁺ 1 1 R.X))) ∙ R.signal
