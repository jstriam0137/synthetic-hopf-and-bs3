{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorFiniteCohomology where

-- The actual Hom complex of each finite exterior free resolution has
-- zero differential. Its genuine positive-degree cohomology is the
-- group of F₂-valued functions on natural degree vectors of the given
-- total degree. The computation transports to any explicitly split
-- free resolution by the proved actual comparison and homotopies.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.LinearHomGroup as LH
import HopfInvariantOne.Algebra.FreeResolutionComparison as RC
import HopfInvariantOne.Algebra.ResolutionDualCohomology as DC
import HopfInvariantOne.Algebra.ZeroDifferentialCohomology as Zero
import HopfInvariantOne.Algebra.ExteriorTensorBasis as B
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as A
import HopfInvariantOne.Algebra.ExteriorGradedDifferential as G
import HopfInvariantOne.Algebra.ExteriorFiniteResolution as Finite

private
  module BS = CommRingStr (BoolCR .snd)

  data All {X : Type₀} (P : X → Type₀) : List X → Type₀ where
    nil : All P []
    cons : {x : X} {xs : List X} → P x → All P xs → All P (x ∷ xs)

  map-all : {X Y : Type₀} {P : X → Type₀} {Q : Y → Type₀}
    (f : X → Y) → ((x : X) → P x → Q (f x))
    → {xs : List X} → All P xs → All Q (map f xs)
  map-all f pointwise nil = nil
  map-all f pointwise (cons p ps) = cons (pointwise _ p) (map-all f pointwise ps)

  augmented-coefficients : (n : ℕ) (i : B.Index n)
    → All (λ s → A.ring-augmentation n .fst (s .D.Step.coefficient) ≡ false) (D.steps n i)
  augmented-coefficients zero i = nil
  augmented-coefficients (suc n) (zero , i) = map-all _ (λ s p → p) (augmented-coefficients n i)
  augmented-coefficients (suc n) (suc k , i) = cons
    (IsCommRingHom.pres0 (A.ring-augmentation n .snd))
    (map-all _ (λ s p → p) (augmented-coefficients n i))

module Construction (n : ℕ) where
  private
    module Resolution = Finite.Construction n
    R = Resolution.R
    K = Resolution.K
    module TotalFree = D.At n
    module Gr = G.Construction n
    module C = DC.Construction R K K Resolution.augmented-complex
    module Evaluation (q : ℕ) = LH.FreeEvaluation R (Resolution.Index (suc q)) K

    kill-basis : (f : LeftModuleHom TotalFree.Free K) (i : B.Index n) (r : B.Coefficient n .fst)
      → A.ring-augmentation n .fst r ≡ false → f .fst (TotalFree.inclusion i .fst r) ≡ false
    kill-basis f i r augmented = cong (f .fst) (sym (TotalFree.scalar-generator i r))
      ∙ IsLeftModuleHom.pres⋆ (f .snd) r (TotalFree.generator i)
      ∙ cong (λ b → BS._·_ b (f .fst (TotalFree.generator i))) augmented

    kill-sum : (f : LeftModuleHom TotalFree.Free K) {i : B.Index n} (ss : List (D.Step n i))
      → All (λ s → A.ring-augmentation n .fst (s .D.Step.coefficient) ≡ false) ss
      → f .fst (D.sumSteps n ss) ≡ false
    kill-sum f [] nil = IsLeftModuleHom.pres0 (f .snd)
    kill-sum f (s ∷ ss) (cons p ps) = IsLeftModuleHom.pres+ (f .snd)
        (TotalFree.inclusion (s .D.Step.destination) .fst (s .D.Step.coefficient)) (D.sumSteps n ss)
      ∙ cong₂ BS._+_ (kill-basis f (s .D.Step.destination) (s .D.Step.coefficient) p) (kill-sum f ss ps)

  total-functional-differential : (f : LeftModuleHom TotalFree.Free K) (x : TotalFree.Free .fst)
    → f .fst (D.differential n .fst x) ≡ false
  total-functional-differential f = FM.Construction.hom-agreement R (B.Index n) K
    (compLeftModuleHom (D.differential n) f) (FM.Maps.zeroHom R TotalFree.Free K)
    (λ i → cong (f .fst) (D.on-generator n i) ∙ kill-sum f (D.steps n i) (augmented-coefficients n i))

  graded-functional-differential : (q : ℕ) (f : LeftModuleHom (Gr.At.Free q) K)
    (x : Gr.At.Free (suc q) .fst) → f .fst (Gr.differential q .fst x) ≡ false
  graded-functional-differential q f x =
    cong (f .fst) (sym (Gr.At.extract-include q (Gr.differential q .fst x)))
    ∙ cong (λ y → f .fst (Gr.At.extract q .fst y)) (Gr.include-differential q x)
    ∙ total-functional-differential (compLeftModuleHom (Gr.At.extract-linear q) f) (Gr.At.include (suc q) .fst x)

  differential-zero : (q : ℕ) (f : C.Cochains q .fst)
    → C.differential q .fst f ≡ AbGroupStr.0g (C.Cochains (suc q) .snd)
  differential-zero q f = LH.Construction.hom-path R (Gr.At.Free (suc q)) K
    (funExt (graded-functional-differential q f))

  private
    module Quotient (q : ℕ) = Zero.Construction (C.complex q)
      (differential-zero q) (differential-zero (suc q))

  Cohomology Values : ℕ → AbGroup ℓ-zero
  Cohomology = C.Cohomology
  Values q = Evaluation.Values q

  equivalence : (q : ℕ) → AbGroupEquiv (Cohomology q) (Values q)
  equivalence q = compGroupEquiv (Quotient.equivalence q) (Evaluation.equivalence q)

  class-from-values : (q : ℕ) → (Resolution.Index (suc q) → Bool) → Cohomology q .fst
  class-from-values q values = C.Homology.class q (functional , differential-zero (suc q) functional)
    where
    functional : LeftModuleHom (Gr.At.Free (suc q)) K
    functional = FM.Construction.extend R (Resolution.Index (suc q)) K values

  class-values : (q : ℕ) (values : Resolution.Index (suc q) → Bool) (i : Resolution.Index (suc q))
    → equivalence q .fst .fst (class-from-values q values) i ≡ values i
  class-values q values = FM.Construction.extend-on-generator R (Resolution.Index (suc q)) K values

  module AnySplitFreeResolution (I : ℕ → Type₀) (S : RC.FreeComplex R K I)
    (split : RC.Splitting (RC.asComplex S)) where
    private
      module Compare = DC.Comparison R K K I Resolution.Index
        S Resolution.complex split Resolution.splitting (B.two-zero n)

    cohomology-equivalence : (q : ℕ)
      → AbGroupEquiv (DC.Construction.Cohomology R K K (RC.asComplex S) q) (Values q)
    cohomology-equivalence q = compGroupEquiv (Compare.equivalence q) (equivalence q)
