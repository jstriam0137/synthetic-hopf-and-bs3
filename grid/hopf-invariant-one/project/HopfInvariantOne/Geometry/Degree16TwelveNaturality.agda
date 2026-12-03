{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree16TwelveNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.DyadicSpanReflection as Span
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree16TwelveDyadicTerms as Twelve
open Gr.SquareGroups
open Gr.SquareMap
module At {M N : Gr.SquareGroups} (f : Gr.SquareMap M N) (u : M .groups 0 .fst) (v : N .groups 0 .fst)
  (fund : f .component 0 .fst u ≡ v) where
  private
    g = Span.At.generators M u
    h = Span.At.generators N v
    same : (j : Fin 5) → f .component (suc (Five.shift j)) .fst (g j) ≡ h j
    same j = f .commutes 0 (suc (Five.shift j)) u ∙ cong (N .squares 0 (suc (Five.shift j)) .fst) fund
  abstract
    value : (j : Twelve.Index) → f .component 16 .fst (Twelve.At.value M u j) ≡ Twelve.At.value N v j
    value j = Span.E.map-evaluation f g (Twelve.term j) ∙ Span.E.generators-evaluation N _ h same (Twelve.term j)
