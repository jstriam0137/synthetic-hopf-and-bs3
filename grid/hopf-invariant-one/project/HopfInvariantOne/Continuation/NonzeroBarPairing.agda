{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NonzeroBarPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Sigma
import Cubical.Data.FinData.Base as F
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; compGroupHom)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationBarDuality as Dual
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.FiniteDualSeparation as Test
import HopfInvariantOne.Continuation.ActualBarFinitePoints as Points

module At (range : G.Cutoffs) (n d : ℕ) where
  private
    module B = Bar.In range d
    module M = BG.Cohomology d n
    module P = Points.At range n d
    module Q = Points.At range (suc n) d
    e = G.In.At.comparison range n d .fst
    e′ = G.In.At.comparison range (suc n) d .fst
  module Cycle (z : M.Cycles .fst) (nonzero : ¬ (M.class z ≡ M.Hg.0g)) where
    χ = e′ .fst (z .fst)
    private
      module S = Test.Separate (B.boundary n) χ Q.finite-bar P.finite-bar
      nonextension : ¬ Test.At.Extension (B.boundary n) χ
      nonextension (h , agrees) = nonzero (M.image→class-zero z PT.∣ x , M.cycle≡ boundary ∣₁)
        where
        x = invEq e h
        boundary : BG.d d n .fst x ≡ z .fst
        boundary = sym (retEq e′ _) ∙ cong (invEq e′) (Dual.At.dual-chain range n d x
          ∙ cong (compGroupHom (B.boundary n)) (secEq e h) ∙ GroupHom≡ (funExt agrees)) ∙ retEq e′ (z .fst)
      using-order : (k : ℕ) → F.Fin k ≃ P.Index → PT.∥ S.Witness ∥₁
      using-order k order = S.detect k (λ i → P.at (order .fst i)) separate nonextension
        where
        separate : (x y : B.B n .fst) → ((i : F.Fin k) → P.chart .fst .fst x (order .fst i) ≡ P.chart .fst .fst y (order .fst i)) → x ≡ y
        separate x y eq = sym (retEq (P.chart .fst) x) ∙ cong (invEq (P.chart .fst))
          (funExt λ i → let p = secEq order i in sym (cong (P.chart .fst .fst x) p)
            ∙ eq (invEq order i) ∙ cong (P.chart .fst .fst y) p) ∙ retEq (P.chart .fst) y

    detects : PT.∥ Σ[ v ∈ B.B (suc n) .fst ] (B.boundary n .fst v ≡ AbGroupStr.0g (B.B n .snd)) × (χ .fst v ≡ true) ∥₁
    detects = PT.map (λ { ((v , p) , q) → v , p , q }) (PT.rec PT.squash₁
      (λ o → using-order (P.finite .fst) (FinData≃SumFin ∙ₑ invEquiv o)) (P.finite .snd))
