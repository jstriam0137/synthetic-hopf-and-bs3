{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseFibreReduction where

-- Identify the projection of the integral Bockstein fibre with
-- the chosen reduction, before passing to cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.HITs.PropositionalTruncation as T
import CoefficientNormalization
import IntegralReductionFibre
import MappedFibreProjection
import SphereReductionDomain

module At (k : ℕ) where
  module A = IntegralReductionFibre.At k
  module I = SphereReductionDomain.At (suc k)
  open A using (β; e; j)
  abstract
    reads : j ≡ I.s
    reads = T.rec (CoefficientNormalization.At.level (suc k) _ _) (λ p → p) A.reads

    null : β ∘∙ I.s ≡ const∙ _ _
    null = cong (β ∘∙_) (sym reads)
      ∙ constantPointed≡ _ (funExt λ x → snd (fst (fst e) x))

  module Along {X : Pointed₀} (q : X →∙ I.K (2 + k))
      (p : β ∘∙ q ≡ const∙ _ _) where
    private
      extension : Σ[ u ∈ (X →∙ I.Z) ] j ∘∙ u ≡ q
      extension = MappedFibreProjection.At.factors β e q p
    abstract
      integral : X →∙ I.Z
      integral = fst extension

      reduces : I.s ∘∙ integral ≡ q
      reduces = cong (_∘∙ integral) (sym reads) ∙ snd extension
