{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeRealPair where

-- The two-axis monomial r s³. Its reading in bidegree (4,12)
-- separates Sq⁸ Sq³ Sq¹ from the companion Sq¹⁰ Sq².

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRedGr; coHom≅coHomRed)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import SuspendedProjectiveClass using (K)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import TowerProjectiveRead as Pair

open import Cubical.Data.Nat using (module PlusBis)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (⌣-1ₕDep)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as Ring
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-left)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
import HopfInvariantOne.Geometry.ProjectiveMonomialCartan as M
import ProbeSuspensionTracks

B = Product∙ (K 1) (K 1)
u : B →∙ K 4
u = (λ { (x , y) → mul 1 3 x (mul 1 2 y (mul 1 1 y y)) }) , mul-zero-left 1 3 _

private
  abstract
    fundamental : RP.gen 1 ≡ ∣ (λ x → x) ∣₂
    fundamental = sym (subst (λ q → snd q ≡ RP.gen (fst q)) identifies refl)
      where
      identifies : Path (Σ[ n ∈ ℕ ] coHom n ℤ/2 RP.X) (1 , RP.gen 1) (1 , ∣ (λ x → x) ∣₂)
      identifies = sym (ΣPathP (Ring.+'-suc₁ 0 , subst-filler RP.C.H (Ring.+'-suc₁ 0) _))
        ∙ ΣPathP (sym (PlusBis.+'-comm 0 1) , ⌣-1ₕDep {G'' = ℤ/2Ring} {A = RP.X} 1 ∣ (λ x → x) ∣₂)

    class : ∣ fst u ∣₂ ≡ Pair.B.realize (M.append (M.single false 1) true 3)
    class = cong₂ (Pair.A.cupH⁺ 1 3)
      (cong (coHomFun 1 fst) (sym fundamental))
      (cong (coHomFun 3 snd) (cong₂ (RP.C.cupH⁺ 1 2) (sym fundamental)
        (cong₂ (RP.C.cupH⁺ 1 1) (sym fundamental) (sym fundamental)
          ∙ RP.cup 1 1 true true) ∙ RP.cup 1 2 true true))

module S = ProbeSuspensionTracks.At B 4 u
module L = S.L
R = L.U 47

χ : AbGroupHom (coHomRedGr 16 ℤ/2 B) Scalars
χ = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (coHom≅coHomRed 15 ℤ/2 B)))
  (Pair.coordinate 4 12 16)

abstract
  left-8-3-1 : fst χ (SqRed⁺ 8 8 (SqRed⁺ 5 3 (SqRed⁺ 4 1 (∣ u ∣₂)))) ≡ true
  left-8-3-1 = cong (λ z → fst (Pair.coordinate 4 12 16) (Pair.A.SqH⁺ 8 8 (Pair.A.SqH⁺ 5 3 (Pair.A.SqH⁺ 4 1 (z))))) class
    ∙ Pair.product 4 12 (1 ∷ 3 ∷ 8 ∷ []) 1 3
  left-8-4 : fst χ (SqRed⁺ 8 8 (SqRed⁺ 4 4 (∣ u ∣₂))) ≡ true
  left-8-4 = cong (λ z → fst (Pair.coordinate 4 12 16) (Pair.A.SqH⁺ 8 8 (Pair.A.SqH⁺ 4 4 (z)))) class
    ∙ Pair.product 4 12 (4 ∷ 8 ∷ []) 1 3
  left-9-2-1 : fst χ (SqRed⁺ 7 9 (SqRed⁺ 5 2 (SqRed⁺ 4 1 (∣ u ∣₂)))) ≡ false
  left-9-2-1 = cong (λ z → fst (Pair.coordinate 4 12 16) (Pair.A.SqH⁺ 7 9 (Pair.A.SqH⁺ 5 2 (Pair.A.SqH⁺ 4 1 (z))))) class
    ∙ Pair.product 4 12 (1 ∷ 2 ∷ 9 ∷ []) 1 3
  left-9-3 : fst χ (SqRed⁺ 7 9 (SqRed⁺ 4 3 (∣ u ∣₂))) ≡ false
  left-9-3 = cong (λ z → fst (Pair.coordinate 4 12 16) (Pair.A.SqH⁺ 7 9 (Pair.A.SqH⁺ 4 3 (z)))) class
    ∙ Pair.product 4 12 (3 ∷ 9 ∷ []) 1 3
  left-10-2 : fst χ (SqRed⁺ 6 10 (SqRed⁺ 4 2 (∣ u ∣₂))) ≡ false
  left-10-2 = cong (λ z → fst (Pair.coordinate 4 12 16) (Pair.A.SqH⁺ 6 10 (Pair.A.SqH⁺ 4 2 (z)))) class
    ∙ Pair.product 4 12 (2 ∷ 10 ∷ []) 1 3
  left-11-1 : fst χ (SqRed⁺ 5 11 (SqRed⁺ 4 1 (∣ u ∣₂))) ≡ false
  left-11-1 = cong (λ z → fst (Pair.coordinate 4 12 16) (Pair.A.SqH⁺ 5 11 (Pair.A.SqH⁺ 4 1 (z)))) class
    ∙ Pair.product 4 12 (1 ∷ 11 ∷ []) 1 3
  left-12 : fst χ (SqRed⁺ 4 12 (∣ u ∣₂)) ≡ false
  left-12 = cong (λ z → fst (Pair.coordinate 4 12 16) (Pair.A.SqH⁺ 4 12 (z))) class
    ∙ Pair.product 4 12 (12 ∷ []) 1 3
