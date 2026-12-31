{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReductionSuspension where

-- Integral cohomology suspension with the same mod-two convention
-- as the Steenrod operations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso; Susp∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.ZCohomology.Gysin using (module g-base; genFunSpace)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn)
open import HopfInvariantOne.Geometry.CircleCupEquivalence using (cup-circle; cup-circle-zero)
open import HopfInvariantOne.Geometry.EMCircleDetection using (circle-loop)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using
  (circle-loop-natural; cup-loop∙; cup-suspend)
open import HopfInvariantOne.Geometry.CofiberCounit using (adjoint-postcompose)
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Serre.SphereCrossDetection as Detect
import CoefficientShift
import CoefficientNormalization
open ST using (∣_∣₂)

module At (k : ℕ) where
  private module A = CoefficientNormalization.At (suc k) using (Z; s)
  private module B = CoefficientNormalization.At (2 + k) using (K; Z; choose; s)
  q = 2 + k
  m = suc q
  open B using (K)

  private
    module C = CoefficientShift.On 1 k ℤ/2 using (shift; shifts)
    module Q = Sphere.Top q using (S; gen; nonzero)
    module D = Detect.At 1 q (typ Q.S) using (reflects-zero)

    e : A.Z ≃∙ (S₊∙ 1 →∙ B.Z ∙)
    fst e = g-base.G 1 q , g-base.isEquivG 1 q
    snd e = →∙Homogeneous≡ (isHomogeneousKn m)
      (funExt λ x → ⌣ₖ-0ₖ 1 q (fst (genFunSpace 1) x))

    binary : A.Z →∙ (S₊∙ 1 →∙ K m ∙)
    binary = (cup-circle q , cup-circle-zero q) ∘∙ A.s

    abstract
      nonzero : ¬ (binary ≡ C.shift e (const∙ _ _))
      nonzero h = Q.nonzero (T.rec (ST.squash₂ _ _)
        (λ path → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} q) path))
        (Iso.fun ST.PathIdTrunc₀Iso (D.reflects-zero ∣ fst Q.gen ∣₂
          (cong ∣_∣₂ (funExt λ { (x , y) i → fst (fst (h i) Tr.∣ y ∣ₕ) x })))))

      sphere : C.shift e B.s ≡ binary
      sphere = B.choose (C.shift e) (C.shifts e) binary nonzero

    point : A.Z →∙ Ω B.Z
    point = (λ y → circle-loop (fst (≃∙map e) y))
      , (cong circle-loop (snd e) ∙ sym (rUnit refl))

    abstract
      loop : Ω→ B.s ∘∙ point ≡ cup-loop∙ q ∘∙ A.s
      loop = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y →
        sym (circle-loop-natural B.s (fst (≃∙map e) y)) ∙ cong (λ z → circle-loop (fst z y)) sphere)

  raise : {X : Pointed₀} → (X →∙ A.Z) → Susp∙ (typ X) →∙ B.Z
  raise u = Iso.fun ΩSuspAdjointIso (point ∘∙ u)

  abstract
    reads : {X : Pointed₀} (u : X →∙ A.Z) →
      B.s ∘∙ raise u ≡ cup-suspend q (A.s ∘∙ u)
    reads u = adjoint-postcompose (point ∘∙ u) B.s ∙ cong (Iso.fun ΩSuspAdjointIso)
      (sym (∘∙-assoc (Ω→ B.s) point u) ∙ cong (_∘∙ u) loop ∙ ∘∙-assoc (cup-loop∙ q) A.s u)
