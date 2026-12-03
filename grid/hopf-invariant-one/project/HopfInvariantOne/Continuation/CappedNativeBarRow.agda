{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedNativeBarRow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.NativeRightBarCap as Cap
import HopfInvariantOne.Continuation.RightCapReindex as Weight

module At (range : G.Cutoffs) (j : ℕ) (β : N.N j 1 .fst) (p k K w : ℕ)
  (split : k + j ≡ K) (small : w ≤ k) (large : w ≤ K) (X : Pointed₀) where
  private
    ar = p + 1
    module B = Bar.In range using (B; free-leading)
    module V = Word.At range p K w large X
    module S = Word.At range ar k w small X
    module C (i : ℕ) = Cap.At range i j β using (reduced; full)
    H : ℕ → AbGroup ℓ-zero
    H d = coHomRedGr (suc d) ℤ/2 X
  shift : (i : ℕ) → K + i ≡ k + (i + j)
  shift i = cong (_+ i) (sym split) ∙ sym (+-assoc k j i) ∙ cong (k +_) (+-comm j i)
  fits : ∀ i → i + j ≤ w → i ≤ w
  fits i b = ≤-trans ≤SumLeft b
  module From (v : V.Values) where
    private
      Reduced : (d : ℕ) → Type₀
      Reduced d = d ≤ w → AbGroupHom (B.B d ar) (S.H d)
      Full : (d : ℕ) → Type₀
      Full d = d ≤ w → AbGroupHom (B.free-leading d ar) (S.H d)
      module D (i : ℕ) (b : i + j ≤ w) where
        cast = Grade.At.hom H (shift i)
        red : AbGroupHom (B.B (i + j) ar) (S.H (i + j))
        red = compGroupHom (C.reduced i p) (compGroupHom (v i (fits i b)) cast)
        full : AbGroupHom (B.free-leading (i + j) ar) (S.H (i + j))
        full = compGroupHom (C.full i p) (compGroupHom (V.In.extension v i (fits i b)) cast)
      module R = Weight.At j Reduced D.red (λ _ _ _ → trivGroupHom)
      module F = Weight.At j Full D.full (λ _ _ _ → trivGroupHom)
    values : S.Values
    values = R.all
    map : (d : ℕ) → Full d
    map = F.all
    open R public using () renaming (selected to values-above; misses to values-below)
    open F public using () renaming (selected to map-above; misses to map-below)
