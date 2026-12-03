{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FreeResolutionHomotopy where

-- The constructive uniqueness part of free-resolution comparison in
-- characteristic two. Explicit target cycle primitives lift the
-- difference of two chain maps to an actual linear chain homotopy.
-- Consequently any two split actual free resolutions are connected
-- by chain maps whose composites are chain homotopic to identities.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.FreeResolutionComparison as RC

module CharacteristicTwo (R : Ring ℓ-zero)
  (two-zero : RingStr._+_ (R .snd) (RingStr.1r (R .snd)) (RingStr.1r (R .snd))
    ≡ RingStr.0r (R .snd)) where
  private module Rs = RingStr (R .snd)

  double-zero : (M : LeftModule R ℓ-zero) (x : M .fst)
    → LeftModuleStr._+_ (M .snd) x x ≡ LeftModuleStr.0m (M .snd)
  double-zero M x = sym (cong₂ Ms._+_ (Ms.⋆IdL x) (Ms.⋆IdL x))
    ∙ sym (Ms.⋆DistL+ Rs.1r Rs.1r x)
    ∙ cong (Ms._⋆ x) two-zero ∙ ModuleTheory.⋆AnnihilL R M x
    where module Ms = LeftModuleStr (M .snd)

  cancel-last : (M : LeftModule R ℓ-zero) (x y : M .fst)
    → LeftModuleStr._+_ (M .snd) (LeftModuleStr._+_ (M .snd) x y) y ≡ x
  cancel-last M x y = sym (Ms.+Assoc x y y)
    ∙ cong (Ms._+_ x) (double-zero M y) ∙ Ms.+IdR x
    where module Ms = LeftModuleStr (M .snd)

identity : {R : Ring ℓ-zero} {K : LeftModule R ℓ-zero} (C : RC.AugmentedComplex R K) → RC.ChainMap C C
identity C .RC.ChainMap.map n = idLeftModuleHom (RC.AugmentedComplex.object C n)
identity C .RC.ChainMap.augmentation-square x = refl
identity C .RC.ChainMap.differential-square n x = refl

compose : {R : Ring ℓ-zero} {K : LeftModule R ℓ-zero} {C D E : RC.AugmentedComplex R K}
  → RC.ChainMap C D → RC.ChainMap D E → RC.ChainMap C E
compose f g .RC.ChainMap.map n = compLeftModuleHom (RC.ChainMap.map f n) (RC.ChainMap.map g n)
compose f g .RC.ChainMap.augmentation-square x =
  RC.ChainMap.augmentation-square g (RC.ChainMap.map f 0 .fst x) ∙ RC.ChainMap.augmentation-square f x
compose f g .RC.ChainMap.differential-square n x =
  RC.ChainMap.differential-square g n (RC.ChainMap.map f (suc n) .fst x)
  ∙ cong (RC.ChainMap.map g n .fst) (RC.ChainMap.differential-square f n x)

record Homotopy {R : Ring ℓ-zero} {K : LeftModule R ℓ-zero} {C D : RC.AugmentedComplex R K}
  (f g : RC.ChainMap C D) : Type₀ where
  private
    module C = RC.AugmentedComplex C
    module D = RC.AugmentedComplex D
    module f = RC.ChainMap f
    module g = RC.ChainMap g
  field
    homotopy : (n : ℕ) → LeftModuleHom (C.object n) (D.object (suc n))
    zero-square : (x : C.object 0 .fst)
      → D.differential 0 .fst (homotopy 0 .fst x)
        ≡ LeftModuleStr._+_ (D.object 0 .snd) (f.map 0 .fst x) (g.map 0 .fst x)
    positive-square : (n : ℕ) (x : C.object (suc n) .fst)
      → LeftModuleStr._+_ (D.object (suc n) .snd)
          (D.differential (suc n) .fst (homotopy (suc n) .fst x))
          (homotopy n .fst (C.differential n .fst x))
        ≡ LeftModuleStr._+_ (D.object (suc n) .snd) (f.map (suc n) .fst x) (g.map (suc n) .fst x)

module Construction (R : Ring ℓ-zero) (K : LeftModule R ℓ-zero) (I : ℕ → Type₀)
  (S : RC.FreeComplex R K I) (T : RC.AugmentedComplex R K) (split : RC.Splitting T)
  (two-zero : RingStr._+_ (R .snd) (RingStr.1r (R .snd)) (RingStr.1r (R .snd))
    ≡ RingStr.0r (R .snd))
  (f g : RC.ChainMap (RC.asComplex S) T) where
  private
    module Source = RC.FreeComplex S
    module Target = RC.AugmentedComplex T
    module Spl = RC.Splitting split
    module F = RC.FreeTerms R I
    module f = RC.ChainMap f
    module g = RC.ChainMap g
    module Char = CharacteristicTwo R two-zero
    module M = FM.Maps R

    first-defect : LeftModuleHom (F.object 0) (Target.object 0)
    first-defect = M.addHom (F.object 0) (Target.object 0) (f.map 0) (g.map 0)

    first-closed : (x : F.object 0 .fst) → RC.Closed.Cycle T 0 (first-defect .fst x)
    first-closed x = IsLeftModuleHom.pres+ (Target.augmentation .snd) (f.map 0 .fst x) (g.map 0 .fst x)
      ∙ cong₂ (LeftModuleStr._+_ (K .snd)) (f.augmentation-square x) (g.augmentation-square x)
      ∙ Char.double-zero K (Source.augmentation .fst x)

    first-value : I 0 → Target.object 1 .fst
    first-value i = Spl.choose-cycle 0 (first-defect .fst (F.At.generator 0 i))
      (first-closed (F.At.generator 0 i))

    first-map : LeftModuleHom (F.object 0) (Target.object 1)
    first-map = F.At.extend 0 (Target.object 1) first-value

    first-square : (x : F.object 0 .fst)
      → Target.differential 0 .fst (first-map .fst x) ≡ first-defect .fst x
    first-square = F.At.hom-agreement 0 (Target.object 0)
      (compLeftModuleHom first-map (Target.differential 0)) first-defect
      (λ i → cong (Target.differential 0 .fst) (F.At.extend-on-generator 0 (Target.object 1) first-value i)
        ∙ Spl.covers-cycle 0 (first-defect .fst (F.At.generator 0 i)) (first-closed (F.At.generator 0 i)))

    -- Only the homotopy equation on source boundaries is needed to
    -- make the following lifting problem a cycle. It is maintained
    -- explicitly in the induction state.
    Stage : ℕ → Type₀
    Stage n = Σ[ h ∈ LeftModuleHom (F.object n) (Target.object (suc n)) ]
      ((x : F.object (suc n) .fst)
        → Target.differential n .fst (h .fst (Source.differential n .fst x))
          ≡ LeftModuleStr._+_ (Target.object n .snd)
            (f.map n .fst (Source.differential n .fst x)) (g.map n .fst (Source.differential n .fst x)))

    defect : (n : ℕ) → Stage n → LeftModuleHom (F.object (suc n)) (Target.object (suc n))
    defect n stage = M.addHom (F.object (suc n)) (Target.object (suc n))
      (M.addHom (F.object (suc n)) (Target.object (suc n)) (f.map (suc n)) (g.map (suc n)))
      (compLeftModuleHom (Source.differential n) (stage .fst))

    defect-closed : (n : ℕ) (stage : Stage n) (x : F.object (suc n) .fst)
      → RC.Closed.Cycle T (suc n) (defect n stage .fst x)
    defect-closed n stage x = IsLeftModuleHom.pres+ (Target.differential n .snd)
        (LeftModuleStr._+_ (Target.object (suc n) .snd) (f.map (suc n) .fst x) (g.map (suc n) .fst x))
        (stage .fst .fst (Source.differential n .fst x))
      ∙ cong₂ (LeftModuleStr._+_ (Target.object n .snd))
        (IsLeftModuleHom.pres+ (Target.differential n .snd) (f.map (suc n) .fst x) (g.map (suc n) .fst x)
          ∙ cong₂ (LeftModuleStr._+_ (Target.object n .snd)) (f.differential-square n x) (g.differential-square n x))
        (stage .snd x)
      ∙ Char.double-zero (Target.object n)
        (LeftModuleStr._+_ (Target.object n .snd)
          (f.map n .fst (Source.differential n .fst x)) (g.map n .fst (Source.differential n .fst x)))

    nextValue : (n : ℕ) → Stage n → I (suc n) → Target.object (suc (suc n)) .fst
    nextValue n stage i = Spl.choose-cycle (suc n) (defect n stage .fst (F.At.generator (suc n) i))
      (defect-closed n stage (F.At.generator (suc n) i))

    nextMap : (n : ℕ) → Stage n → LeftModuleHom (F.object (suc n)) (Target.object (suc (suc n)))
    nextMap n stage = F.At.extend (suc n) (Target.object (suc (suc n))) (nextValue n stage)

    next-square : (n : ℕ) (stage : Stage n) (x : F.object (suc n) .fst)
      → Target.differential (suc n) .fst (nextMap n stage .fst x) ≡ defect n stage .fst x
    next-square n stage = F.At.hom-agreement (suc n) (Target.object (suc n))
      (compLeftModuleHom (nextMap n stage) (Target.differential (suc n))) (defect n stage)
      (λ i → cong (Target.differential (suc n) .fst)
          (F.At.extend-on-generator (suc n) (Target.object (suc (suc n))) (nextValue n stage) i)
        ∙ Spl.covers-cycle (suc n) (defect n stage .fst (F.At.generator (suc n) i))
          (defect-closed n stage (F.At.generator (suc n) i)))

    nextStage : (n : ℕ) → Stage n → Stage (suc n)
    nextStage n stage .fst = nextMap n stage
    nextStage n stage .snd x = next-square n stage (Source.differential (suc n) .fst x)
      ∙ cong (LeftModuleStr._+_ (Target.object (suc n) .snd)
          (LeftModuleStr._+_ (Target.object (suc n) .snd)
            (f.map (suc n) .fst (Source.differential (suc n) .fst x))
            (g.map (suc n) .fst (Source.differential (suc n) .fst x))))
          (cong (stage .fst .fst) (Source.differential-squared n x) ∙ IsLeftModuleHom.pres0 (stage .fst .snd))
      ∙ LeftModuleStr.+IdR (Target.object (suc n) .snd) _

    stages : (n : ℕ) → Stage n
    stages zero = first-map , (λ x → first-square (Source.differential 0 .fst x))
    stages (suc n) = nextStage n (stages n)

  homotopy : Homotopy f g
  homotopy .Homotopy.homotopy n = stages n .fst
  homotopy .Homotopy.zero-square = first-square
  homotopy .Homotopy.positive-square n x =
    cong (λ z → LeftModuleStr._+_ (Target.object (suc n) .snd) z
      (stages n .fst .fst (Source.differential n .fst x))) (next-square n (stages n) x)
    ∙ Char.cancel-last (Target.object (suc n))
      (LeftModuleStr._+_ (Target.object (suc n) .snd) (f.map (suc n) .fst x) (g.map (suc n) .fst x))
      (stages n .fst .fst (Source.differential n .fst x))

module Comparison (R : Ring ℓ-zero) (K : LeftModule R ℓ-zero) (I J : ℕ → Type₀)
  (S : RC.FreeComplex R K I) (T : RC.FreeComplex R K J)
  (splitS : RC.Splitting (RC.asComplex S)) (splitT : RC.Splitting (RC.asComplex T))
  (two-zero : RingStr._+_ (R .snd) (RingStr.1r (R .snd)) (RingStr.1r (R .snd))
    ≡ RingStr.0r (R .snd)) where

  forward : RC.ChainMap (RC.asComplex S) (RC.asComplex T)
  forward = RC.Construction.chainMap R K I S (RC.asComplex T) splitT

  backward : RC.ChainMap (RC.asComplex T) (RC.asComplex S)
  backward = RC.Construction.chainMap R K J T (RC.asComplex S) splitS

  left-homotopy : Homotopy (compose forward backward) (identity (RC.asComplex S))
  left-homotopy = Construction.homotopy R K I S (RC.asComplex S) splitS two-zero
    (compose forward backward) (identity (RC.asComplex S))

  right-homotopy : Homotopy (compose backward forward) (identity (RC.asComplex T))
  right-homotopy = Construction.homotopy R K J T (RC.asComplex T) splitT two-zero
    (compose backward forward) (identity (RC.asComplex T))
