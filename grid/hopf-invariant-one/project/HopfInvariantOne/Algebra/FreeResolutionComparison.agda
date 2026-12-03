{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FreeResolutionComparison where

-- Constructive free-resolution lifting. Every source term is the
-- actual free-module HIT. A specified augmentation section and cycle
-- primitive in the target determine actual linear chain maps, by
-- induction on the homological degree. No choice axiom is used.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
import HopfInvariantOne.Algebra.FreeModule as FM

record AugmentedComplex (R : Ring ℓ-zero) (K : LeftModule R ℓ-zero) : Type₁ where
  field
    object : ℕ → LeftModule R ℓ-zero
    differential : (n : ℕ) → LeftModuleHom (object (suc n)) (object n)
    augmentation : LeftModuleHom (object zero) K
    differential-squared : (n : ℕ) (x : object (suc (suc n)) .fst)
      → differential n .fst (differential (suc n) .fst x) ≡ LeftModuleStr.0m (object n .snd)
    augmentation-differential : (x : object 1 .fst)
      → augmentation .fst (differential zero .fst x) ≡ LeftModuleStr.0m (K .snd)

module Closed {R : Ring ℓ-zero} {K : LeftModule R ℓ-zero} (C : AugmentedComplex R K) where
  private module C = AugmentedComplex C

  Cycle : (n : ℕ) → C.object n .fst → Type₀
  Cycle zero x = C.augmentation .fst x ≡ LeftModuleStr.0m (K .snd)
  Cycle (suc n) x = C.differential n .fst x ≡ LeftModuleStr.0m (C.object n .snd)

record Splitting {R : Ring ℓ-zero} {K : LeftModule R ℓ-zero} (C : AugmentedComplex R K) : Type₀ where
  private module C = AugmentedComplex C
  field
    choose-zero : K .fst → C.object zero .fst
    covers-zero : (x : K .fst) → C.augmentation .fst (choose-zero x) ≡ x
    choose-cycle : (n : ℕ) (x : C.object n .fst) → Closed.Cycle C n x → C.object (suc n) .fst
    covers-cycle : (n : ℕ) (x : C.object n .fst) (closed : Closed.Cycle C n x)
      → C.differential n .fst (choose-cycle n x closed) ≡ x

module FreeTerms (R : Ring ℓ-zero) (I : ℕ → Type₀) where
  module At (n : ℕ) = FM.Construction R (I n)
  object : ℕ → LeftModule R ℓ-zero
  object n = At.Free n

record FreeComplex (R : Ring ℓ-zero) (K : LeftModule R ℓ-zero) (I : ℕ → Type₀) : Type₀ where
  private module F = FreeTerms R I
  field
    differential : (n : ℕ) → LeftModuleHom (F.object (suc n)) (F.object n)
    augmentation : LeftModuleHom (F.object zero) K
    differential-squared : (n : ℕ) (x : F.object (suc (suc n)) .fst)
      → differential n .fst (differential (suc n) .fst x) ≡ LeftModuleStr.0m (F.object n .snd)
    augmentation-differential : (x : F.object 1 .fst)
      → augmentation .fst (differential zero .fst x) ≡ LeftModuleStr.0m (K .snd)

asComplex : {R : Ring ℓ-zero} {K : LeftModule R ℓ-zero} {I : ℕ → Type₀}
  → FreeComplex R K I → AugmentedComplex R K
asComplex {R} {I = I} S .AugmentedComplex.object = FreeTerms.object R I
asComplex S .AugmentedComplex.differential = FreeComplex.differential S
asComplex S .AugmentedComplex.augmentation = FreeComplex.augmentation S
asComplex S .AugmentedComplex.differential-squared = FreeComplex.differential-squared S
asComplex S .AugmentedComplex.augmentation-differential = FreeComplex.augmentation-differential S

record ChainMap {R : Ring ℓ-zero} {K : LeftModule R ℓ-zero}
  (C D : AugmentedComplex R K) : Type₀ where
  private
    module C = AugmentedComplex C
    module D = AugmentedComplex D
  field
    map : (n : ℕ) → LeftModuleHom (C.object n) (D.object n)
    augmentation-square : (x : C.object zero .fst)
      → D.augmentation .fst (map zero .fst x) ≡ C.augmentation .fst x
    differential-square : (n : ℕ) (x : C.object (suc n) .fst)
      → D.differential n .fst (map (suc n) .fst x) ≡ map n .fst (C.differential n .fst x)

module Construction (R : Ring ℓ-zero) (K : LeftModule R ℓ-zero) (I : ℕ → Type₀)
  (S : FreeComplex R K I) (T : AugmentedComplex R K) (split : Splitting T) where
  private
    module Source = FreeComplex S
    module Target = AugmentedComplex T
    module Spl = Splitting split
    module F = FreeTerms R I

  first-map : LeftModuleHom (F.object zero) (Target.object zero)
  first-map = F.At.extend zero (Target.object zero)
    (λ i → Spl.choose-zero (Source.augmentation .fst (F.At.generator zero i)))

  first-square : (x : F.object zero .fst)
    → Target.augmentation .fst (first-map .fst x) ≡ Source.augmentation .fst x
  first-square = F.At.hom-agreement zero K (compLeftModuleHom first-map Target.augmentation) Source.augmentation
    (λ i → cong (Target.augmentation .fst)
      (F.At.extend-on-generator zero (Target.object zero)
        (λ j → Spl.choose-zero (Source.augmentation .fst (F.At.generator zero j))) i)
      ∙ Spl.covers-zero (Source.augmentation .fst (F.At.generator zero i)))

  private
    -- The next lifting problem is already known to consist of cycles.
    -- Packaging this invariant avoids mutual recursion through proofs.
    Stage : ℕ → Type₀
    Stage n = Σ[ f ∈ LeftModuleHom (F.object n) (Target.object n) ]
      ((x : F.object (suc n) .fst) → Closed.Cycle T n (f .fst (Source.differential n .fst x)))

    nextValue : (n : ℕ) → Stage n → I (suc n) → Target.object (suc n) .fst
    nextValue n stage i = Spl.choose-cycle n
      (stage .fst .fst (Source.differential n .fst (F.At.generator (suc n) i)))
      (stage .snd (F.At.generator (suc n) i))

    nextMap : (n : ℕ) → Stage n → LeftModuleHom (F.object (suc n)) (Target.object (suc n))
    nextMap n stage = F.At.extend (suc n) (Target.object (suc n)) (nextValue n stage)

    next-square : (n : ℕ) (stage : Stage n) (x : F.object (suc n) .fst)
      → Target.differential n .fst (nextMap n stage .fst x)
        ≡ stage .fst .fst (Source.differential n .fst x)
    next-square n stage = F.At.hom-agreement (suc n) (Target.object n)
      (compLeftModuleHom (nextMap n stage) (Target.differential n))
      (compLeftModuleHom (Source.differential n) (stage .fst))
      (λ i → cong (Target.differential n .fst)
          (F.At.extend-on-generator (suc n) (Target.object (suc n)) (nextValue n stage) i)
        ∙ Spl.covers-cycle n
          (stage .fst .fst (Source.differential n .fst (F.At.generator (suc n) i)))
          (stage .snd (F.At.generator (suc n) i)))

    nextStage : (n : ℕ) → Stage n → Stage (suc n)
    nextStage n stage .fst = nextMap n stage
    nextStage n stage .snd x = next-square n stage (Source.differential (suc n) .fst x)
      ∙ cong (stage .fst .fst) (Source.differential-squared n x)
      ∙ IsLeftModuleHom.pres0 (stage .fst .snd)

    stages : (n : ℕ) → Stage n
    stages zero = first-map , (λ x → first-square (Source.differential zero .fst x)
      ∙ Source.augmentation-differential x)
    stages (suc n) = nextStage n (stages n)

  chainMap : ChainMap (asComplex S) T
  chainMap .ChainMap.map n = stages n .fst
  chainMap .ChainMap.augmentation-square = first-square
  chainMap .ChainMap.differential-square n = next-square n (stages n)
