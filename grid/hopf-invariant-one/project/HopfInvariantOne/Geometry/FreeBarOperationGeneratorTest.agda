{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarOperationGeneratorTest where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeBarGradedGeneratorTest as Gen
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as Native

module At (range : G.Cutoffs) (s w : ℕ) (H : ℕ → AbGroup ℓ-zero) where
  private
    module P (r : ℕ) = Bar.In range r using (free-leading; unit-leading)
    module A = Gen.At range s w H using (Maps; module Compare)
  module From (f g : A.Maps) where
    private module T = A.Compare f g using (Units; Prefixes; complete)
    Units = T.Units
    Action = (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (ok : suc a + t ≤ w) → H t .fst → H (suc a + t) .fst
    module To (act : Action) where
      IsLinear : A.Maps → Type₀
      IsLinear map = (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (ok : suc a + t ≤ w) (x : P.free-leading t s .fst) →
        map (suc a + t) ok .fst (Native.At.action range a θ t s .fst x) ≡ act a θ t ok (map t (≤-trans ≤SumRight ok) .fst x)
      complete : Units → IsLinear f → IsLinear g → (r : ℕ) (b : r ≤ w) (z : P.free-leading r s .fst) → f r b .fst z ≡ g r b .fst z
      complete units left right = T.complete units prefixes
        where
        prefixes : T.Prefixes
        prefixes a θ t ok z = sym (cong (f (suc a + t) ok .fst) same) ∙ left a θ t ok u
          ∙ cong (act a θ t ok) (units t (≤-trans ≤SumRight ok) z)
          ∙ sym (right a θ t ok u) ∙ cong (g (suc a + t) ok .fst) same
          where
          u = P.unit-leading t s .fst z
          same = Native.At.on-unit range a θ t s z
