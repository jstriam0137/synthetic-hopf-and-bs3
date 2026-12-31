{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TowerProbeComparison where

-- Compare all eleven columns on a common fibre. Only three of the imposed
-- equations affect cohomology in degrees at most 59.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ; lUnitₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import StableProfiles using (P2; R2)
open import SteenrodChains using (shift)
open import SuspendedProjectiveClass using (K)
open import TowerProbe using (G; v; x; w)
open import TwentyRelativeDomain using (add)
open import ProbeComparisonAxis public using (Index; d; part)
import ProbeComparisonAxis
import MarkedHighNull
import ProjectiveAxisSupport
import SphereReductionDomain

module I = SphereReductionDomain.At 46
module Entry = ProjectiveAxisSupport.On G x v w
open Entry public using (entry)

X = Product∙ G I.Z
g : X →∙ G
g = fst , refl
c : X →∙ I.Z
c = snd , refl

High = Product∙ (K 60) (Product∙ (K 61) (Product∙ (K 63) (K 75)))
Y = Product∙ (K 51) (Product∙ (K 53) (Product∙ (K 59) High))

pair : {A B C : Pointed₀} → (A →∙ B) → (A →∙ C) → A →∙ Product∙ B C
pair a b = (λ y → fst a y , fst b y) , λ j → snd a j , snd b j

column : (i : ℕ) → X →∙ K (d i)
column i = add (d i) (entry i ∘∙ g) (part (I.s ∘∙ c) (v ∘∙ g) i)

q : X →∙ Y
q = pair (column 3) (pair (column 5) (pair (column 6)
    (pair (column 7) (pair (column 8) (pair (column 9) (column 10))))))

private
  abstract
    cancel : (n : ℕ) (u v : EM ℤ/2 n) → u +ₖ v ≡ 0ₖ n → u ≡ v
    cancel n u v t = sym (rUnitₖ n u) ∙ cong (u +ₖ_) (sym (+ₖ≡id-ℤ/2 n v))
      ∙ assocₖ n u v v ∙ cong (_+ₖ v) t ∙ lUnitₖ n v

module From (U : Pointed₀) (p : U →∙ G) where
  D = Product∙ U I.Z
  to-X : D →∙ X
  to-X = pair (p ∘∙ (fst , refl)) (snd , refl)
  f = q ∘∙ to-X
  V = fiber∙ f
  r : V →∙ D
  r = fst , refl
  to-U : V →∙ U
  to-U = (fst , refl) ∘∙ r
  to-G = p ∘∙ to-U
  χ : V →∙ I.Z
  χ = (snd , refl) ∘∙ r
  letter = I.s ∘∙ χ
  second = v ∘∙ to-G
  line = MarkedHighNull.pair χ second
  private module Axis = ProbeComparisonAxis.On V letter second

  private
    Proof : ℕ → Type
    Proof i = coHomFun∙ (d i) to-G ∣ entry i ∣₂ ≡ ∣ part letter second i ∣₂
    read : (i : ℕ) →
      ((y : typ V) → fst (entry i) (fst to-G y) +ₖ fst (part letter second i) y ≡ 0ₖ (d i)) →
      Proof i
    read i h = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (d i))
      (funExt λ y → cancel (d i) (fst (entry i) (fst to-G y)) (fst (part letter second i) y) (h y)))

    abstract
      value : (i : Index) → Proof (fst i)
      value (0 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)
      value (1 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)
      value (2 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)
        ∙ sym (cong (coHomFun∙ 48 χ) (I.gap (Sq⁺∙ 47 1 ∘∙ I.s)))
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)
      value (3 , tt) = read 3 λ y j → fst (snd y j)
      value (4 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)
      value (5 , tt) = read 5 λ y j → fst (snd (snd y j))
      value (6 , tt) = read 6 λ y j → fst (snd (snd (snd y j)))
      value (7 , tt) = read 7 λ y j → fst (snd (snd (snd (snd y j))))
      value (8 , tt) = read 8 λ y j → fst (snd (snd (snd (snd (snd y j)))))
      value (9 , tt) = read 9 λ y j → fst (snd (snd (snd (snd (snd (snd y j))))))
      value (10 , tt) = read 10 λ y j → snd (snd (snd (snd (snd (snd (snd y j))))))

  abstract
    row : (i : Index) → coHomFun∙ (d (fst i)) to-G ∣ entry (fst i) ∣₂
      ≡ Axis.C.expression (shift P2 (fst i)) (R2 (fst i))
    row i = value i ∙ sym (Axis.reads i)
