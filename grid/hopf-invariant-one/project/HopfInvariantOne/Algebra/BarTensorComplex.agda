{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.BarTensorComplex where

-- The genuine augmented tensor bar complex of a characteristic-two
-- ring acting on a module. All faces are actual linear maps, all
-- simplicial identities hold, and insertion of the ring unit gives
-- explicit lifts of every augmented cycle. Freeness over a specified
-- coefficient-field basis is a subsequent presentation theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Empty as Empty using ()
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.TensorLeftModule as TensorModule
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.SimplicialDifferential as Simplicial
import HopfInvariantOne.Algebra.FreeResolutionComparison as Resolution
import HopfInvariantOne.Algebra.FreeResolutionHomotopy as Homotopy

module LinearSum (R : Ring ℓ-zero) (M N : LeftModule R ℓ-zero) where
  private
    Source = LeftModule→AbGroup M
    Target = LeftModule→AbGroup N
    module NS = LeftModuleStr (N .snd)

  sum : (k : ℕ) → (Fin.Fin k → LeftModuleHom M N) → LeftModuleHom M N
  sum k fs = FM.Maps.fromAdditive R additive linear
    where
    additive : AbGroupHom Source Target
    additive = Sum.HomFamily.sumHom Source Target k (λ i → FM.Maps.underlying R (fs i))
    scalar : (r : R .fst) → AbGroupHom Target Target
    scalar r = NS._⋆_ r , makeIsGroupHom (NS.⋆DistR+ r)
    linear : (r : R .fst) (x : M .fst)
      → additive .fst (LeftModuleStr._⋆_ (M .snd) r x) ≡ NS._⋆_ r (additive .fst x)
    linear r x = Sum.Summation.sum-cong Target k
      (λ i → fs i .fst (LeftModuleStr._⋆_ (M .snd) r x))
      (λ i → NS._⋆_ r (fs i .fst x))
      (λ i → IsLeftModuleHom.pres⋆ (fs i .snd) r x)
      ∙ sym (Sum.HomSummation.preserves-sum (scalar r) k (λ i → fs i .fst x))

module Construction (R : Ring ℓ-zero) (K : LeftModule R ℓ-zero)
  (two-zero : RingStr._+_ (R .snd) (RingStr.1r (R .snd)) (RingStr.1r (R .snd)) ≡ RingStr.0r (R .snd)) where
  private
    module Char = Homotopy.CharacteristicTwo R two-zero
    module KS = LeftModuleStr (K .snd)

  Object : ℕ → LeftModule R ℓ-zero
  Object zero = K
  Object (suc q) = TensorModule.Construction.Module R (LeftModule→AbGroup (Object q))

  Group : ℕ → AbGroup ℓ-zero
  Group q = LeftModule→AbGroup (Object q)

  face : (q : ℕ) → Fin.Fin (suc q) → LeftModuleHom (Object (suc q)) (Object q)
  face q Fin.zero = TensorModule.Counit.linear R (Object q)
  face zero (Fin.suc ())
  face (suc q) (Fin.suc i) = TensorModule.Mapping.linear R (Group (suc q)) (Group q)
    (FM.Maps.underlying R (face q i))

  face-identity : (q : ℕ) (i j : Fin.Fin (suc q)) → Fin.toℕ i ≤ Fin.toℕ j
    → (x : Object (suc (suc q)) .fst)
    → face q i .fst (face (suc q) (Fin.suc j) .fst x)
      ≡ face q j .fst (face (suc q) (Fin.weakenFin i) .fst x)
  face-identity q Fin.zero j ordered = TensorModule.Naturality.counit-natural R
    (Object (suc q)) (Object q) (face q j)
  face-identity zero (Fin.suc ()) j ordered
  face-identity (suc q) (Fin.suc i) Fin.zero ordered = Empty.rec (¬-<-zero ordered)
  face-identity (suc q) (Fin.suc i) (Fin.suc j) ordered = Tensor.hom-ext
    (compGroupHom (FM.Maps.underlying R (face (suc (suc q)) (Fin.suc (Fin.suc j))))
      (FM.Maps.underlying R (face (suc q) (Fin.suc i))))
    (compGroupHom (FM.Maps.underlying R (face (suc (suc q)) (Fin.weakenFin (Fin.suc i))))
      (FM.Maps.underlying R (face (suc q) (Fin.suc j))))
    (λ r x → cong (λ y → _⊗_ {AGr = Ring→AbGroup R} {BGr = Group q} r y)
      (face-identity q i j (pred-≤-pred ordered) x))

  unit : (q : ℕ) → AbGroupHom (Group q) (Group (suc q))
  unit q = TensorModule.Construction.unit R (Group q)

  face-unit-first : (q : ℕ) (x : Object q .fst) → face q Fin.zero .fst (unit q .fst x) ≡ x
  face-unit-first q = TensorModule.Counit.unit-counit R (Object q)

  face-unit-later : (q : ℕ) (i : Fin.Fin (suc q)) (x : Object (suc q) .fst)
    → face (suc q) (Fin.suc i) .fst (unit (suc q) .fst x) ≡ unit q .fst (face q i .fst x)
  face-unit-later q i x = refl

  augmented-differential : (q : ℕ) → LeftModuleHom (Object (suc q)) (Object q)
  augmented-differential q = LinearSum.sum R (Object (suc q)) (Object q) (suc q) (face q)

  private
    BarGroups : ℕ → AbGroup ℓ-zero
    BarGroups q = Group (suc q)

    faces : Simplicial.Faces BarGroups
    faces .Simplicial.Faces.face q i = FM.Maps.underlying R (face (suc q) i)
    faces .Simplicial.Faces.simplicial q = face-identity (suc q)

    module Differential = Simplicial.Differential BarGroups faces (λ q → Char.double-zero (Object (suc q)))

  differential : (q : ℕ) → LeftModuleHom (Object (suc (suc q))) (Object (suc q))
  differential q = augmented-differential (suc q)

  differential-squared : (q : ℕ) (x : Object (suc (suc (suc q))) .fst)
    → differential q .fst (differential (suc q) .fst x) ≡ LeftModuleStr.0m (Object (suc q) .snd)
  differential-squared = Differential.d-squared

  augmentation : LeftModuleHom (Object 1) K
  augmentation = face zero Fin.zero

  augmentation-differential : (x : Object 2 .fst) → augmentation .fst (differential zero .fst x) ≡ KS.0m
  augmentation-differential x = Sum.HomSummation.preserves-sum
      (FM.Maps.underlying R augmentation) 2 (λ i → face 1 i .fst x)
    ∙ cong (KS._+_ (augmentation .fst (face 1 Fin.zero .fst x)))
      (KS.+IdR (augmentation .fst (face 1 (Fin.suc Fin.zero) .fst x))
        ∙ face-identity zero Fin.zero Fin.zero ≤-refl x)
    ∙ Char.double-zero K (augmentation .fst (face 1 Fin.zero .fst x))

  unit-formula : (q : ℕ) (x : Object (suc q) .fst)
    → differential q .fst (unit (suc q) .fst x)
      ≡ LeftModuleStr._+_ (Object (suc q) .snd) x (unit q .fst (augmented-differential q .fst x))
  unit-formula q x = cong₂ (LeftModuleStr._+_ (Object (suc q) .snd))
    (face-unit-first (suc q) x)
    (Sum.Summation.sum-cong (Group (suc q)) (suc q)
      (λ i → face (suc q) (Fin.suc i) .fst (unit (suc q) .fst x))
      (λ i → unit q .fst (face q i .fst x))
      (λ i → face-unit-later q i x)
      ∙ sym (Sum.HomSummation.preserves-sum (unit q) (suc q) (λ i → face q i .fst x)))

  complex : Resolution.AugmentedComplex R K
  complex .Resolution.AugmentedComplex.object q = Object (suc q)
  complex .Resolution.AugmentedComplex.differential = differential
  complex .Resolution.AugmentedComplex.augmentation = augmentation
  complex .Resolution.AugmentedComplex.differential-squared = differential-squared
  complex .Resolution.AugmentedComplex.augmentation-differential = augmentation-differential

  private
    cycle-lift-law : (q : ℕ) (x : Object (suc q) .fst) (closed : Resolution.Closed.Cycle complex q x)
      → differential q .fst (unit (suc q) .fst x) ≡ x
    cycle-lift-law zero x closed = unit-formula zero x
      ∙ cong (LeftModuleStr._+_ (Object 1 .snd) x)
        (cong (unit zero .fst) (KS.+IdR (augmentation .fst x) ∙ closed)
          ∙ IsGroupHom.pres1 (unit zero .snd))
      ∙ LeftModuleStr.+IdR (Object 1 .snd) x
    cycle-lift-law (suc q) x closed = unit-formula (suc q) x
      ∙ cong (LeftModuleStr._+_ (Object (suc (suc q)) .snd) x)
        (cong (unit (suc q) .fst) closed ∙ IsGroupHom.pres1 (unit (suc q) .snd))
      ∙ LeftModuleStr.+IdR (Object (suc (suc q)) .snd) x

  splitting : Resolution.Splitting complex
  splitting .Resolution.Splitting.choose-zero = unit zero .fst
  splitting .Resolution.Splitting.covers-zero = face-unit-first zero
  splitting .Resolution.Splitting.choose-cycle q x closed = unit (suc q) .fst x
  splitting .Resolution.Splitting.covers-cycle = cycle-lift-law
