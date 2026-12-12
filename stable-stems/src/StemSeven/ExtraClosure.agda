{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
-- Additional relations and the two nontrivial degree-ten reductions.
module StemSeven.ExtraClosure where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Embed
import HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal as Total
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Algebra.AdemWordCancellation as C
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base using (module AbGroupStr)
import StemSeven.ExtraRelations as Xs
import StemSeven.HighObservationExpressions as W

module At (X : Pointed₀) (u : coHomRed 20 ℤ/2 X) where
  private
    module M = Ops.Construction (X .fst) using (total; Sq)
    module A = Adem.Construction (X .fst) using (action)
    module E = Embed.At X using (embed; square; faithful)
    module T = Total.At X (Fin 4) (EMCoordinates.degree W.first) using (evaluate; comparison)
    module R₀ = C.At.With M.total A.action (Exp.At.double-zero (X .fst)) (E.embed 20 .fst u)
    shifted = Gr.shift (R.CohomologySquares X)
  squares : W.E.Generators shifted
  squares j = Sq.SqRed⁺ 20 (suc (W.offset (j .fst))) u
  private
    comparison : {d : ℕ} (t : W.E.Term d) → E.embed (suc d) .fst (W.E.evaluate shifted squares t)
      ≡ T.evaluate (λ j → M.Sq (suc (W.offset (j .fst))) .fst (E.embed 20 .fst u)) t
    comparison t = T.comparison squares t ∙ cong (λ g → T.evaluate g t) (funExt λ j → E.square 20 (suc (W.offset (j .fst))) u)
    module H = AbGroupStr (M.total .snd)
    open H using (+IdR; _+_)
    op : ℕ → M.total .fst → M.total .fst
    op i = M.Sq i .fst
    u' = E.embed 20 .fst u
  abstract
    closes8 : W.E.evaluate shifted squares Xs.r8 ≡ 0ₕ∙ 28
    closes8 = E.faithful 28 _ _ (comparison Xs.r8
      ∙ R₀.cancels 6 ((4 ∷ 4 ∷ []) ∷ (6 ∷ 2 ∷ []) ∷ (7 ∷ 1 ∷ []) ∷ []) refl
      ∙ sym (IsGroupHom.pres1 (E.embed 28 .snd)))

    closes10 : W.E.evaluate shifted squares Xs.r10 ≡ 0ₕ∙ 30
    closes10 = E.faithful 30 _ _ (comparison Xs.r10
      ∙ R₀.cancels 6 ((2 ∷ 8 ∷ []) ∷ (4 ∷ 2 ∷ 4 ∷ []) ∷ (7 ∷ 2 ∷ 1 ∷ []) ∷ (8 ∷ 2 ∷ []) ∷ []) refl
      ∙ sym (IsGroupHom.pres1 (E.embed 30 .snd)))

    word73 : W.E.evaluate shifted squares Xs.l73 ≡ Sq.SqRed⁺ 23 7 (Sq.SqRed⁺ 20 3 u)
    word73 = E.faithful 30 _ _ (comparison Xs.l73
      ∙ sym (+IdR _) ∙ sym (R₀.sound 6 ((7 ∷ 1 ∷ 2 ∷ []) ∷ []))
      ∙ R₀.sound 6 ((7 ∷ 3 ∷ []) ∷ []) ∙ +IdR _
      ∙ sym (Embed.At.word-agrees X 20 (7 ∷ 3 ∷ []) u))

    word10 : W.E.evaluate shifted squares Xs.l10 ≡ Sq.SqRed⁺ 20 10 u
    word10 = E.faithful 30 _ _ (comparison Xs.l10
      ∙ cong (op 2 (op 8 u') +_) (sym (+IdR _))
      ∙ sym (R₀.sound 6 ((2 ∷ 8 ∷ []) ∷ (9 ∷ 1 ∷ []) ∷ []))
      ∙ R₀.sound 6 ((10 ∷ []) ∷ []) ∙ +IdR _
      ∙ sym (Embed.At.word-agrees X 20 (10 ∷ []) u))
