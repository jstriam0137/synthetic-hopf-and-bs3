{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree16TwelveDyadicTerms where
open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Fin.Base using (fzero; fsuc)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.DyadicSpanReflection as Span
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead public using (Index)
open Index

term : Index → Span.E.Term 16
term w9-4-2-1 = (Span.E.square 9 (Span.E.square 4 (Span.E.square 2 (Span.E.generator fzero))))
term w10-4-2 = (Span.E.square 10 (Span.E.square 4 (Span.E.generator (fsuc fzero))))
term w10-5-1 = (Span.E.square 10 (Span.E.square 5 (Span.E.generator fzero)))
term w11-4-1 = (Span.E.square 11 (Span.E.square 4 (Span.E.generator fzero)))
term w11-5 = (Span.E.square 11 (Span.E.square 1 (Span.E.generator (fsuc (fsuc fzero)))))
term w12-3-1 = (Span.E.square 12 (Span.E.square 3 (Span.E.generator fzero)))
term w12-4 = (Span.E.square 12 (Span.E.generator (fsuc (fsuc fzero))))
term w13-2-1 = (Span.E.square 13 (Span.E.square 2 (Span.E.generator fzero)))
term w13-3 = (Span.E.square 13 (Span.E.square 1 (Span.E.generator (fsuc fzero))))
term w14-2 = (Span.E.square 14 (Span.E.generator (fsuc fzero)))
term w15-1 = (Span.E.square 15 (Span.E.generator fzero))
term w16 = (Span.E.generator (fsuc (fsuc (fsuc (fsuc fzero)))))


module At (M : Gr.SquareGroups) (u : M .Gr.SquareGroups.groups 0 .fst) where
  private
    g = Span.At.generators M u
    module H = AbGroupStr (M .Gr.SquareGroups.groups 16 .snd)
  value : Index → M .Gr.SquareGroups.groups 16 .fst
  value j = Span.E.evaluate M g (term j)
  combination : List Index → Span.E.Term 16
  combination [] = Span.E.zero-term
  combination (j ∷ js) = Span.E.sum (term j) (combination js)
  read : List Index → M .Gr.SquareGroups.groups 16 .fst
  read [] = H.0g
  read (j ∷ js) = value j H.+ read js
  agrees : (v : List Index) → Span.E.evaluate M g (combination v) ≡ read v
  agrees [] = refl
  agrees (j ∷ js) = cong (H._+_ (value j)) (agrees js)
  Covers = (x : M .Gr.SquareGroups.groups 16 .fst) → PT.∥ Σ[ v ∈ List Index ] read v ≡ x ∥₁
  suffices : Covers → Span.At.Covers M u
  suffices enough x = PT.map (λ { (v , p) → combination v , agrees v ∙ p }) (enough x)
