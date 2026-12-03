{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeFirstDifferentialKernels where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; module FiberLES)
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as Canon
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (n : ℕ) where
  private
    module F = FiberLES f
    module G = FiberLES g
    module S = Canon.Sequence f n
    module H = AbGroupStr (πAb n (fiber∙ f) .snd)
  pinned = compGroupHom (G.projection (suc n)) (F.boundary n)
  shifted = Dual.Duality.relative-first-differential f g n
  module On (x : πAb (suc n) (fiber∙ g) .fst) where
    private
      p = G.projection (suc n) .fst x
      compare : shifted .fst x ≡ S.boundary .fst p
      compare = Canon.relative-first-as-boundary-projection f g n x
        ∙ cong (S.boundary .fst) (sym (funExt⁻ (G.projection-is-actual-map (suc n)) x))
    to-pinned : isInKer shifted x → isInKer pinned x
    to-pinned k = F.image-forward n p (S.kernel-boundary p (sym compare ∙ k))
    to-shifted : isInKer pinned x → isInKer shifted x
    to-shifted k = compare ∙ PT.rec (H.is-set _ _) (λ { (y , q) →
      cong (S.boundary .fst) (sym q) ∙ S.boundary-forward-zero y }) (F.kernel-boundary n p k)
