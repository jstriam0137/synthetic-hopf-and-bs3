{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedNativeBarAxes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tagged
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.CappedNativeBarRow as CapRow
import HopfInvariantOne.Continuation.CappedWordAxis as Axis
import HopfInvariantOne.Continuation.NativeRightBarCap as Cap

module At (range : G.Cutoffs) (j : ℕ) (β : N.N j 1 .fst) (p k K w : ℕ)
  (split : k + j ≡ K) (small : w ≤ k) (large : w ≤ K) (X : Pointed₀) where
  private
    ar = p + 1
    module B = Bar.In range using (B; unit-leading; positive-leading)
    module V = Word.At range p K w large X
    module S = Word.At range ar k w small X
    module T = Tagged.On X using (tag; cast)
    module C (i : ℕ) = Cap.At range i j β using (reduced; full)
    module R = CapRow.At range j β p k K w split small large X
    module A (n : ℕ) = Axis.At range j β k K w X R.shift n
  module From (v : V.Values) where
    private
      module M = R.From v
      module Reduced = A.For p M.values v
      bar : (d : ℕ) → d ≤ w → AbGroupHom (B.B d (suc ar)) (S.H d)
      bar d b = compGroupHom (B.positive-leading d ar) (M.map d b)
      old : (i : ℕ) → i ≤ w → AbGroupHom (B.B i (suc p)) (V.H i)
      old i b = compGroupHom (B.positive-leading i p) (V.In.extension v i b)
      module Positive = A.For (suc p) bar old
      reduced-high : Reduced.Above
      reduced-high i b c z = cong (λ m → T.tag (k + (i + j)) (m b .fst z)) (M.values-above i)
        ∙ sym (T.cast (R.shift i) (v i (R.fits i b) .fst (C.reduced i p .fst z)))
        ∙ cong (λ h → T.tag (K + i) (v i h .fst (C.reduced i p .fst z))) (isProp≤ (R.fits i b) c)
      reduced-low : Reduced.Below
      reduced-low d out b z = cong (λ m → m b .fst z) (M.values-below d out)
      positive-high : Positive.Above
      positive-high i b c z = cong (λ m → T.tag (k + (i + j)) (m b .fst x)) (M.map-above i)
        ∙ sym (T.cast (R.shift i) (ext .fst (C.full i p .fst x)))
        ∙ cong (λ a → T.tag (K + i) (ext .fst a)) (λ t → IsGroupHom.pres1 (C.reduced i p .snd) t , y)
        ∙ cong (λ h → T.tag (K + i) (old i h .fst y)) (isProp≤ (R.fits i b) c)
        where
        x = B.positive-leading (i + j) ar .fst z
        y = C.reduced i (suc p) .fst z
        ext = V.In.extension v i (R.fits i b)
      positive-low : Positive.Below
      positive-low d out b z = cong (λ m → m b .fst (B.positive-leading d ar .fst z)) (M.map-below d out)
    module Red = Reduced.On reduced-high reduced-low
    module Pos = Positive.On positive-high positive-low
