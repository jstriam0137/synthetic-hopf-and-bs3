{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
-- Adapted from StemThree.LowSyzygyClosure for the seventh stem.
module StemSeven.EleventhClosure where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Embed
import HopfInvariantOne.Geometry.ExpressionsIntoTotal as Unshifted
import HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal as Shifted
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import StemSeven.HighObservationExpressions as W
import StemSeven.EleventhSyzygy as Cert

-- The three third-stage cycles have total degrees 3, 6 and 10.
degree : Fin 3 → ℕ
degree (0 , _) = 20
degree (1 , _) = 23
degree (suc (suc _) , _) = 27
module U = Gr.Expressions (Fin 3) degree

t₃ : W.T.Term 21
t₃ = W.T.sum (W.T.square 1 (W.T.generator fzero)) W.T.zero-term
t₆ : W.T.Term 24
t₆ = W.T.sum (W.T.square 1 (W.T.generator (fsuc (fsuc fzero))))
  (W.T.sum (W.T.square 2 (W.T.generator (fsuc fzero)))
  (W.T.sum (W.T.square 4 (W.T.generator fzero)) W.T.zero-term))
terms : (j : Fin 3) → W.T.Term (suc (degree j))
terms (0 , _) = t₃
terms (1 , _) = t₆
terms (suc (suc _) , _) = W.third

fourth : U.Term 28
fourth = U.sum (U.square 1 (U.generator (fsuc (fsuc fzero))))
  (U.sum (U.square 4 (U.square 1 (U.generator (fsuc fzero))))
  (U.sum (U.square 8 (U.generator fzero)) U.zero-term))

module At (X : Pointed₀) (g : W.T.Generators (R.CohomologySquares X)) where
  private
    module M = Ops.Construction (X .fst) using (total; Sq)
    module A = Adem.Construction (X .fst) using (action)
    module H = AbGroupStr (M.total .snd)
    open H using (_+_; 0g; +IdR; +IdL; +Assoc; +Comm)
    module C = Cert.At M.total A.action (Exp.At.double-zero (X .fst))
    module E = Embed.At X using (embed; faithful)
    module T = Unshifted.At X (Fin 4) (EMCoordinates.degree W.second)
    module S = Shifted.At X (Fin 3) degree
    cohom = R.CohomologySquares X
    v : Fin 4 → M.total .fst
    v j = E.embed (EMCoordinates.degree W.second j) .fst (g j)
    a = v fzero
    b = v (fsuc fzero)
    c = v (fsuc (fsuc fzero))
    d = v W.i₈
    module Law = C.On a b c d
  columns : U.Generators (Gr.shift cohom)
  columns j = W.T.evaluate cohom g (terms j)
  private
    total-values : Fin 3 → M.total .fst
    total-values (0 , _) = Law.t₃
    total-values (1 , _) = Law.t₆
    total-values (suc (suc _) , _) = Law.t₁₀
    same : (j : Fin 3) → E.embed (suc (degree j)) .fst (columns j) ≡ total-values j
    same (0 , _) = T.comparison g t₃
    same (1 , _) = T.comparison g t₆
    same (suc (suc _) , _) = T.comparison g W.third
  abstract
    closes : U.evaluate (Gr.shift cohom) columns fourth ≡ 0ₕ∙ 29
    closes = E.faithful 29 _ _ (S.comparison columns fourth
      ∙ cong (λ p → S.evaluate p fourth) (funExt same)
      ∙ Law.closes ∙ sym (IsGroupHom.pres1 (E.embed 29 .snd)))
