{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeInputAlong where

-- The fixed comparison columns come with a specific null of the
-- probe input. This proof retains the actual paths, including both
-- integral reductions and the path at the last column.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ; lUnitₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import TowerProbeComparison using (X; g; c; module I)
open import TowerProbe using (v; x)
open import PointwiseAdem using (E; add)
open import PointwiseProbeInput using (aux)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (_+_)
open import TowerProbeComparison using (entry; part)
open import ProbeComparisonEntries using () renaming (χ to letter; ν to second)
open import ProbeCalibratedSpace using (module Using)
open import ProbeCalibratedBasis using (Y)
open import ProbeJointInput using (module L)
import PointwiseReduction
import ProbeColumnNull
import ProbeChosenIntegral as T

private
  module A = Using T.chosen using (q)

  abstract
    cancel : (n : ℕ) (u v : E n) → add n u v ≡ 0ₖ n → u ≡ v
    cancel n u v t = sym (rUnitₖ n u) ∙ cong (u +ₖ_) (sym (+ₖ≡id-ℤ/2 n v))
      ∙ assocₖ n u v v ∙ cong (_+ₖ v) t ∙ lUnitₖ n v

    twice : (u v : E 59) → add 59 u (add 59 u v) ≡ 0ₖ 59 → v ≡ 0ₖ 59
    twice u v t = sym (assocₖ 59 u u v ∙ cong (λ w → add 59 w v) (+ₖ≡id-ℤ/2 59 u) ∙ lUnitₖ 59 v) ∙ t

  χ : typ X → E 47
  χ z = fst I.s (fst c z)
  α ν : typ X → E 51
  α z = fst x (fst g z)
  ν z = fst v (fst g z)

  abstract
    first : (z : typ X) → Sq⁺ 51 1 (α z) ≡ 0ₖ 52
    first z = cong (Sq⁺ 51 1) (λ i → fst (T.reduces (~ i)) (fst g z))
      ∙ λ i → fst (PointwiseReduction.At.reduction 50 i) (fst T.map (fst g z))

    third : (z : typ X) → fst A.q z ≡ pt Y → α z ≡ Sq⁺ 47 4 (χ z)
    third z t = (λ i → fst (T.reduces (~ i)) (fst g z))
      ∙ cancel 51 (fst L.s (fst T.map (fst g z))) (Sq⁺ 47 4 (χ z)) (cong fst t)

    fifth : (z : typ X) → fst A.q z ≡ pt Y → Sq⁺ 51 2 (ν z) ≡ Sq⁺ 49 4 (Sq⁺ 47 2 (χ z))
    fifth z t = cancel 53 (Sq⁺ 51 2 (ν z)) (Sq⁺ 49 4 (Sq⁺ 47 2 (χ z))) (λ i → fst (snd (t i)))

    sixth : (z : typ X) → fst A.q z ≡ pt Y → Sq⁺ 47 12 (χ z) ≡ 0ₖ 59
    sixth z t = twice (Sq⁺ 51 8 (ν z)) (Sq⁺ 47 12 (χ z)) (λ i → snd (snd (t i)))

abstract
  value : (z : typ X) → fst A.q z ≡ pt Y → fst aux (fst g z) ≡ 0ₖ 60
  value z t = ProbeColumnNull.vanishes (χ z) (α z) (ν z)
    (λ i → fst (PointwiseReduction.At.reduction 46 i) (fst c z)) (first z)
    (third z t) (fifth z t) (sixth z t)

  rows : (z : typ X) → fst A.q z ≡ pt Y → (i : Fin 5) →
    fst (entry (3 + fst i)) (fst g z) ≡ fst (part letter second (3 + fst i)) z
  rows z t (0 , tt) = third z t
  rows z t (1 , tt) = refl
  rows z t (2 , tt) = sym (cong (add 53 (Sq⁺ 51 2 (ν z))) (sym (fifth z t))
    ∙ +ₖ≡id-ℤ/2 53 (Sq⁺ 51 2 (ν z)))
  rows z t (3 , tt) = sym (cong (add 59 (Sq⁺ 51 8 (ν z))) (sixth z t)
    ∙ rUnitₖ 59 (Sq⁺ 51 8 (ν z)))
  rows z t (4 , tt) = ProbeColumnNull.seventh (χ z) (α z)
    (λ i → fst (PointwiseReduction.At.reduction 46 i) (fst c z)) (third z t) (sixth z t)

abstract
  low : (z : typ X) → fst A.q z ≡ pt Y →
    Σ[ _ ∈ (Sq⁺ 51 1 (α z) ≡ 0ₖ 52) ]
    Σ[ _ ∈ (α z ≡ Sq⁺ 47 4 (χ z)) ]
    (Sq⁺ 51 2 (ν z) ≡ Sq⁺ 49 4 (Sq⁺ 47 2 (χ z)))
  low z t = first z , third z t , fifth z t
