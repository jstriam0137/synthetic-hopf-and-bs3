{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TowerProbeMeasure where

-- Evaluate Steenrod words on projective spaces to obtain the degree-20
-- linear functionals used to distinguish the test classes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom; coHom≅coHomRed)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbeBase using (B; u)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import TowerProjectiveRead as Pair

open import TowerProbeRestriction using (lines; class; sixth; power)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun)
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
import HopfInvariantOne.Geometry.ProjectiveMonomialCartan as M
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import Cubical.Data.Bool using (_and_)
open import Cubical.Data.List.Base using (List)

H = λ (d : ℕ) → coHomRedGr d ℤ/2 B
module L₀ = Cartan.Construction (typ B)

χ : AbGroupHom (H 20) Scalars
χ = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (coHom≅coHomRed 19 ℤ/2 B)))
  (compGroupHom (coHomHom 20 lines) (Pair.coordinate 16 4 20))
ψ : AbGroupHom (H 24) Scalars
ψ = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (coHom≅coHomRed 23 ℤ/2 B)))
  (compGroupHom (coHomHom 24 (λ t → lines (t , t))) (Pair.axis 24 24))

private
  module A = M.At RP.X Bool (λ b t → t)
  scalar : List ℕ → ℕ → Bool
  scalar [] n = n Cubical.Data.Nat.≡ᵇ 24
  scalar (i ∷ w) n = choose₂ n i and scalar w (n + i)

  abstract
    idem : (n : ℕ) → A.leaf true n true ≡ RP.gen n
    idem n = ST.elim {B = λ x → coHomFun n (λ (z : RP.X) → z) x ≡ x}
      (λ _ → ST.isSetPathImplicit) (λ _ → refl) (RP.gen n)

    diagonal : (w : List ℕ) (n : ℕ) →
      A.read (A.word-read (Pair.axis 24) w) (M.single true n) ≡ scalar w n
    diagonal [] n = cong (fst (Pair.axis 24 n)) (idem n) ∙ Pair.one 24 n
    diagonal (i ∷ w) n = A.one-square (A.word-read (Pair.axis 24) w) i (M.single true n)
      ∙ cong (choose₂ n i and_) (diagonal w (n + i))

  β₀ : (n : ℕ) → coHomRed n ℤ/2 B → Pair.A.H n
  β₀ n = ST.map (λ f y → fst f (lines y))
  β₁ : (n : ℕ) → coHomRed n ℤ/2 B → RP.C.H n
  β₁ n = ST.map (λ f y → fst f (lines (y , y)))

abstract
  left-4-8 : fst χ (SqRed⁺ 16 4 (SqRed⁺ 8 8 (∣ u ∣₂))) ≡ true
  left-4-8 = cong (λ z → fst (Pair.coordinate 16 4 20) (Pair.A.SqH⁺ 16 4 (Pair.A.SqH⁺ 8 8 (z)))) class
    ∙ Pair.product 16 4 (8 ∷ 4 ∷ []) 6 2
  left-4-6-2 : fst χ (SqRed⁺ 16 4 (SqRed⁺ 10 6 (SqRed⁺ 8 2 (∣ u ∣₂)))) ≡ true
  left-4-6-2 = cong (λ z → fst (Pair.coordinate 16 4 20) (Pair.A.SqH⁺ 16 4 (Pair.A.SqH⁺ 10 6 (Pair.A.SqH⁺ 8 2 (z))))) class
    ∙ Pair.product 16 4 (2 ∷ 6 ∷ 4 ∷ []) 6 2
  left-4-4-4 : fst χ (SqRed⁺ 16 4 (SqRed⁺ 12 4 (SqRed⁺ 8 4 (∣ u ∣₂)))) ≡ true
  left-4-4-4 = cong (λ z → fst (Pair.coordinate 16 4 20) (Pair.A.SqH⁺ 16 4 (Pair.A.SqH⁺ 12 4 (Pair.A.SqH⁺ 8 4 (z))))) class
    ∙ Pair.product 16 4 (4 ∷ 4 ∷ 4 ∷ []) 6 2
  left-8-4 : fst χ (SqRed⁺ 12 8 (SqRed⁺ 8 4 (∣ u ∣₂))) ≡ true
  left-8-4 = cong (λ z → fst (Pair.coordinate 16 4 20) (Pair.A.SqH⁺ 12 8 (Pair.A.SqH⁺ 8 4 (z)))) class
    ∙ Pair.product 16 4 (4 ∷ 8 ∷ []) 6 2
  left-10-2 : fst χ (SqRed⁺ 10 10 (SqRed⁺ 8 2 (∣ u ∣₂))) ≡ true
  left-10-2 = cong (λ z → fst (Pair.coordinate 16 4 20) (Pair.A.SqH⁺ 10 10 (Pair.A.SqH⁺ 8 2 (z)))) class
    ∙ Pair.product 16 4 (2 ∷ 10 ∷ []) 6 2
  left-12 : fst χ (SqRed⁺ 8 12 (∣ u ∣₂)) ≡ false
  left-12 = cong (λ z → fst (Pair.coordinate 16 4 20) (Pair.A.SqH⁺ 8 12 (z))) class
    ∙ Pair.product 16 4 (12 ∷ []) 6 2
  left-6-2-4 : fst χ (SqRed⁺ 14 6 (SqRed⁺ 12 2 (SqRed⁺ 8 4 (∣ u ∣₂)))) ≡ true
  left-6-2-4 = cong (λ z → fst (Pair.coordinate 16 4 20) (Pair.A.SqH⁺ 14 6 (Pair.A.SqH⁺ 12 2 (Pair.A.SqH⁺ 8 4 (z))))) class
    ∙ Pair.product 16 4 (4 ∷ 2 ∷ 6 ∷ []) 6 2
  single-8-4 : fst ψ (SqRed⁺ 16 8 (SqRed⁺ 12 4 (∣ sixth ∣₂))) ≡ false
  single-8-4 = cong (λ z → fst (Pair.axis 24 24) (RP.C.SqH⁺ 16 8 (RP.C.SqH⁺ 12 4 (z)))) (power ∙ sym (idem 12))
    ∙ diagonal (4 ∷ 8 ∷ []) 12
  single-10-2 : fst ψ (SqRed⁺ 14 10 (SqRed⁺ 12 2 (∣ sixth ∣₂))) ≡ false
  single-10-2 = cong (λ z → fst (Pair.axis 24 24) (RP.C.SqH⁺ 14 10 (RP.C.SqH⁺ 12 2 (z)))) (power ∙ sym (idem 12))
    ∙ diagonal (2 ∷ 10 ∷ []) 12
  single-12 : fst ψ (SqRed⁺ 12 12 (∣ sixth ∣₂)) ≡ true
  single-12 = cong (λ z → fst (Pair.axis 24 24) (RP.C.SqH⁺ 12 12 (z))) (power ∙ sym (idem 12))
    ∙ diagonal (12 ∷ []) 12
