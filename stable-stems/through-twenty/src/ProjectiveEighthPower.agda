{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProjectiveEighthPower where

-- The suspended eighth power detects the unique surviving degree-seven
-- primary operation. Its coordinate is fixed on each suspension.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (⌣-1ₕDep)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHom; 0ₕ∙; coHom≅coHomRed)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import HopfInvariantOne.Geometry.IteratedTopSquare using (forget)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-cup-suspension)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-red-equivalence)
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as Gen
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as P
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as Ring
open import SuspendedProjectiveClass

output : ℕ → ℕ
output n = n + 1 + 2 + 4

power : {A : Pointed₀} (n : ℕ) → coHomRed n ℤ/2 A → coHomRed (output n) ℤ/2 A
power n x = SqRed⁺ (n + 1 + 2) 4 (SqRed⁺ (n + 1) 2 (SqRed⁺ n 1 x))

degree : ℕ → ℕ
degree k = output (suc k)

top : (k : ℕ) → coHomRed (degree k) ℤ/2 (Y k)
top k = power (suc k) ∣ line k ∣₂

private
  e : (k : ℕ) → coHomRed (degree k) ℤ/2 (Y k) ≃ coHomRed (degree (suc k)) ℤ/2 (Y (suc k))
  e k = cup-suspension-red-equivalence (degree k)

  abstract
    fundamental : P.gen 1 ≡ forget (Y 0) 1 ∣ line 0 ∣₂
    fundamental = sym (subst (λ q → snd q ≡ P.gen (fst q)) identifies refl)
      where
      identifies : Path (Σ[ n ∈ ℕ ] coHom n ℤ/2 P.X) (1 , P.gen 1) (1 , ∣ (λ x → x) ∣₂)
      identifies = sym (ΣPathP (Ring.+'-suc₁ 0 , subst-filler P.C.H (Ring.+'-suc₁ 0) _))
        ∙ ΣPathP (sym (PlusBis.+'-comm 0 1) , ⌣-1ₕDep {G'' = ℤ/2Ring} {A = P.X} 1 ∣ (λ x → x) ∣₂)

    squared : (n : ℕ) (u : coHomRed n ℤ/2 (Y 0)) → forget (Y 0) n u ≡ P.gen n →
      forget (Y 0) (n + n) (SqRed⁺ n n u) ≡ P.gen (n + n)
    squared n = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      λ f p → P.C.SqH⁺-top n ∣ fst f ∣₂ ∙ cong₂ (P.C.cupH⁺ n n) p p ∙ P.cup n n true true

    eighth : forget (Y 0) 8 (top 0) ≡ P.gen 8
    eighth = squared 4 (SqRed⁺ 2 2 (SqRed⁺ 1 1 ∣ line 0 ∣₂))
      (squared 2 (SqRed⁺ 1 1 ∣ line 0 ∣₂) (squared 1 ∣ line 0 ∣₂ (sym fundamental)))

    stable : (k : ℕ) → top (suc k) ≡ fst (e k) (top k)
    stable k = cong (SqRed⁺ (suc (n + 1 + 2)) 4)
      (cong (SqRed⁺ (suc (n + 1)) 2) (SqRed⁺-cup-suspension n 1 x)
        ∙ SqRed⁺-cup-suspension (n + 1) 2 (SqRed⁺ n 1 x))
      ∙ SqRed⁺-cup-suspension (n + 1 + 2) 4 (SqRed⁺ (n + 1) 2 (SqRed⁺ n 1 x))
      where
      n : ℕ
      n = suc k
      x : coHomRed n ℤ/2 (Y k)
      x = ∣ line k ∣₂

coordinate : (k : ℕ) → coHomRed (degree k) ℤ/2 (Y k) ≃ Bool
coordinate zero = compEquiv (invEquiv (fst (coHom≅coHomRed 7 ℤ/2 (Y 0)))) (Gen.coordinate 8)
coordinate (suc k) = compEquiv (invEquiv (e k)) (coordinate k)

abstract
  reads : (k : ℕ) → fst (coordinate k) (top k) ≡ true
  reads zero = cong (fst (Gen.coordinate 8)) eighth ∙ Gen.reads 8 true
  reads (suc k) = cong (fst (coordinate k))
    (cong (invEq (e k)) (stable k) ∙ retEq (e k) (top k)) ∙ reads k

  reads-zero : (k : ℕ) → fst (coordinate k) (0ₕ∙ (degree k)) ≡ false
  reads-zero zero = Gen.reads 8 false
  reads-zero (suc k) = cong (fst (coordinate k))
    (cong (invEq (e k)) (sym (cong ∣_∣₂ (suspend-null {B = Y k} (degree k) refl)))
      ∙ retEq (e k) (0ₕ∙ (degree k))) ∙ reads-zero k
