{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarPositiveOperationChain where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualOperationBarChains as Chains
import HopfInvariantOne.Geometry.ActualOperationBarDuality as Dual
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as Prefix

import HopfInvariantOne.Algebra.PositiveLeadingOperationAction as Calc

private
  bit : (b : Scalars .fst) → AbGroupStr._+_ (Scalars .snd) b b ≡ AbGroupStr.0g (Scalars .snd)
  bit false = refl
  bit true = refl
  two : (range : Graded.Cutoffs) (d s : ℕ) (z : Bar.In.B range d s .fst) →
    AbGroupStr._+_ (Bar.In.B range d s .snd) z z ≡ AbGroupStr.0g (Bar.In.B range d s .snd)
  two range d s z = Dual.Points.separates range s d _ _ (λ f → IsGroupHom.pres· (f .snd) z z ∙ bit (f .fst z) ∙ sym (IsGroupHom.pres1 (f .snd)))

module At (range : Graded.Cutoffs) (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) where
  private
    r = suc a + t
    module S = Bar.In range t using (B; boundary)
    module T = Bar.In range r using (B; boundary)
  prefix : (s : ℕ) → AbGroupHom (S.B s) (T.B (suc s))
  prefix s = Prefix.At.Prefix.In.prefix range a θ s t
  merge : (s : ℕ) → AbGroupHom (S.B (suc s)) (T.B (suc s))
  merge s = compGroupHom (prefix (suc s)) (Chains.At.face range (suc s) r F.zero)
  open Calc.At S.B T.B S.boundary T.boundary (λ _ → refl) (λ _ → refl)
    (two range t) (two range r) (λ s → Dual.At.square-zero range s t) (λ s → Dual.At.square-zero range s r)
    prefix merge (λ s → Prefix.At.Prefix.Boundary.decompose range a θ s t) public
    using (action; chain; augmented; on-unit; on-positive; merge-boundary)
