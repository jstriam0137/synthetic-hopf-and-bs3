{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
import HopfInvariantOne.SteenrodSource.TotalSquares as Total

module At (X : Pointed₀) (J : Type₀) (degree : J → ℕ) where
  module E = Gr.Expressions J degree
  private
    module T = Total.Construction (X .fst) using (total; Sq)
    module G = AbGroupStr (T.total .snd)
    module R = Reduced.At X using (embed; square)
    shifted = Gr.shift (CohomologySquares X)
  evaluate : (g : J → T.total .fst) {d : ℕ} → E.Term d → T.total .fst
  evaluate g E.zero-term = G.0g
  evaluate g (E.generator j) = g j
  evaluate g (E.sum a b) = evaluate g a G.+ evaluate g b
  evaluate g (E.square i a) = T.Sq i .fst (evaluate g a)

  comparison : (g : E.Generators shifted) {d : ℕ} (t : E.Term d) →
    R.embed (suc d) .fst (E.evaluate shifted g t) ≡ evaluate (λ j → R.embed (suc (degree j)) .fst (g j)) t
  comparison g {d} E.zero-term = IsGroupHom.pres1 (R.embed (suc d) .snd)
  comparison g (E.generator j) = refl
  comparison g {d} (E.sum a b) = IsGroupHom.pres· (R.embed (suc d) .snd) (E.evaluate shifted g a) (E.evaluate shifted g b)
    ∙ cong₂ G._+_ (comparison g a) (comparison g b)
  comparison g (E.square {k} i a) = R.square (suc k) i (E.evaluate shifted g a) ∙ cong (T.Sq i .fst) (comparison g a)
