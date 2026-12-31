{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeJointInput where

-- The real test has only its middle coordinate. Its first relation
-- is constant, its fifth uses the chosen instability homotopy, and
-- its sixth cancels pointwise.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import ProbeCalibratedSpace using (Integral)
open import ProbeCalibratedBasis using (Y)
open import ProbeComparisonEntries using (jv)
open import TowerProbe using (G)
open import TowerProbeComparison using (pair; g; column)
import TowerProbeComparison as E
import ProbeCalibratedSpace as C
import ProbeSuspendedReal as A
import SphereReductionDomain
open import SuspendedProjectiveClass using (K)

module I = SphereReductionDomain.At 54
module L = SphereReductionDomain.At 50
d = jv ∘∙ A.v

abstract
  homogeneous : isHomogeneous Y
  homogeneous (v , w , t) i = Product∙ (isHomogeneousEM {G = ℤ/2} 51 v i)
    (Product∙ (isHomogeneousEM {G = ℤ/2} 53 w i) (isHomogeneousEM {G = ℤ/2} 59 t i))

  both : isHomogeneous (Product∙ I.Z Y)
  both (c , h) i = Product∙ (isHomogeneousKn 55 c i) (homogeneous h i)

  cancel : (n : ℕ) (x y : EM ℤ/2 n) → y ≡ 0ₖ n → x +ₖ (x +ₖ y) ≡ 0ₖ n
  cancel n x y q = cong (x +ₖ_) (cong (x +ₖ_) q ∙ rUnitₖ n x) ∙ +ₖ≡id-ℤ/2 n x

  add : (n : ℕ) {x y : EM ℤ/2 n} → x ≡ 0ₖ n → y ≡ 0ₖ n → x +ₖ y ≡ 0ₖ n
  add n h k = cong₂ _+ₖ_ h k ∙ rUnitₖ n (0ₖ n)

module On (a : Integral)
  (at-zero : (y : typ A.T) → fst (fst a) (fst (g ∘∙ d) y) ≡ pt L.Z) where
  private module M = C.Using a using (q; third)
  abstract
    third : (y : typ A.T) → fst M.third (fst d y) ≡ pt (K 51)
    third y = add 51 (cong (fst L.s) (at-zero y) ∙ snd L.s)
      (snd (Sq⁺∙ 47 4 ∘∙ E.I.s))

    fifth : (y : typ A.T) → fst C.fifth (fst d y) ≡ pt (K 53)
    fifth y = add 53 (λ i → fst (A.square i) y)
      (snd (Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 47 2 ∘∙ E.I.s)))

    sixth : (y : typ A.T) → fst (column 6) (fst d y) ≡ pt (K 59)
    sixth y = cancel 59 (fst (Sq⁺∙ 51 8 ∘∙ A.v) y) _ (snd (Sq⁺∙ 47 12 ∘∙ E.I.s))

    null : (c : G →∙ I.Z) → ((y : typ A.T) → fst c (fst (g ∘∙ d) y) ≡ pt I.Z) →
      pair (c ∘∙ g) M.q ∘∙ d ≡ const∙ _ _
    null c h = →∙Homogeneous≡ both (funExt λ y i → h y i , third y i , fifth y i , sixth y i)
