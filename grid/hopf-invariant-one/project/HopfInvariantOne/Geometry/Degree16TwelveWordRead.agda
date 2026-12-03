{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree16TwelveWordRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Fin.Base using (fzero; fsuc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17SecondLayerEquations as Eq
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.Degree16OddLastSquares as Last
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Word
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)

data Index : Type₀ where
  w9-4-2-1 w10-4-2 w10-5-1 w11-4-1 w11-5 w12-3-1 w12-4 w13-2-1 w13-3 w14-2 w15-1 w16 : Index
term : Index → Col.E.Term 75
term w9-4-2-1 = (Col.E.square 9 (Col.E.square 4 (Col.E.square 2 (Col.E.generator fzero))))
term w10-4-2 = (Col.E.square 10 (Col.E.square 4 (Col.E.generator (fsuc fzero))))
term w10-5-1 = (Col.E.square 10 (Col.E.square 5 (Col.E.generator fzero)))
term w11-4-1 = (Col.E.square 11 (Col.E.square 4 (Col.E.generator fzero)))
term w11-5 = (Col.E.square 11 (Col.E.square 1 (Col.E.generator (fsuc (fsuc fzero)))))
term w12-3-1 = (Col.E.square 12 (Col.E.square 3 (Col.E.generator fzero)))
term w12-4 = (Col.E.square 12 (Col.E.generator (fsuc (fsuc fzero))))
term w13-2-1 = (Col.E.square 13 (Col.E.square 2 (Col.E.generator fzero)))
term w13-3 = (Col.E.square 13 (Col.E.square 1 (Col.E.generator (fsuc fzero))))
term w14-2 = (Col.E.square 14 (Col.E.generator (fsuc fzero)))
term w15-1 = (Col.E.square 15 (Col.E.generator fzero))
term w16 = (Col.E.generator (fsuc (fsuc (fsuc (fsuc fzero)))))

module At (X : Pointed₀) (u : coHomRed 60 ℤ/2 X) where
  private
    M = Gr.shift (R.CohomologySquares X)
    g = Eq.At.squares X u
    module H = AbGroupStr (coHomRedGr 76 ℤ/2 X .snd)
  value : Index → coHomRed 76 ℤ/2 X
  value w9-4-2-1 = Word.At.reduced-word X 60 (9 ∷ 4 ∷ 2 ∷ 1 ∷ []) u
  value w10-4-2 = Word.At.reduced-word X 60 (10 ∷ 4 ∷ 2 ∷ []) u
  value w10-5-1 = Word.At.reduced-word X 60 (10 ∷ 5 ∷ 1 ∷ []) u
  value w11-4-1 = Word.At.reduced-word X 60 (11 ∷ 4 ∷ 1 ∷ []) u
  value w11-5 = Word.At.reduced-word X 60 (11 ∷ 5 ∷ []) u
  value w12-3-1 = Word.At.reduced-word X 60 (12 ∷ 3 ∷ 1 ∷ []) u
  value w12-4 = Word.At.reduced-word X 60 (12 ∷ 4 ∷ []) u
  value w13-2-1 = Word.At.reduced-word X 60 (13 ∷ 2 ∷ 1 ∷ []) u
  value w13-3 = Word.At.reduced-word X 60 (13 ∷ 3 ∷ []) u
  value w14-2 = Word.At.reduced-word X 60 (14 ∷ 2 ∷ []) u
  value w15-1 = Word.At.reduced-word X 60 (15 ∷ 1 ∷ []) u
  value w16 = Word.At.reduced-word X 60 (16 ∷ []) u
  agrees : (j : Index) → Col.E.evaluate M g (term j) ≡ value j
  agrees w9-4-2-1 = refl
  agrees w10-4-2 = refl
  agrees w10-5-1 = refl
  agrees w11-4-1 = refl
  agrees w11-5 = sym (cong (SqRed⁺ 65 11) (Last.At.five X u))
  agrees w12-3-1 = refl
  agrees w12-4 = refl
  agrees w13-2-1 = refl
  agrees w13-3 = sym (cong (SqRed⁺ 63 13) (Last.At.three X u))
  agrees w14-2 = refl
  agrees w15-1 = refl
  agrees w16 = refl

  read : List Index → coHomRed 76 ℤ/2 X
  read [] = H.0g
  read (j ∷ js) = value j H.+ read js
  expression : List Index → Col.E.Term 75
  expression [] = Col.E.zero-term
  expression (j ∷ js) = Col.E.sum (term j) (expression js)
  evaluates : (v : List Index) → Col.E.evaluate M g (expression v) ≡ read v
  evaluates [] = refl
  evaluates (j ∷ js) = cong₂ H._+_ (agrees j) (evaluates js)
  Covers = (x : coHomRed 76 ℤ/2 X) → PT.∥ Σ[ v ∈ List Index ] read v ≡ x ∥₁
  from-twelve : Covers → (x : coHomRed 76 ℤ/2 X) → PT.∥ Σ[ t ∈ Col.E.Term 75 ] Col.E.evaluate M g t ≡ x ∥₁
  from-twelve covers x = PT.map (λ { (v , p) → expression v , evaluates v ∙ p }) (covers x)
