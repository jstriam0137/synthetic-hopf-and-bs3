{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17GeometricComposite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Emb
import HopfInvariantOne.Geometry.ExpressionsIntoTotal as Unshifted
import HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal as Shifted
import HopfInvariantOne.Algebra.Cutoff17FiveInputs as Input
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Third
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17RelationFamily as Family
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.FiniteEMTower as EM
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)

module At (X : Pointed₀) where
  private
    module M = Ops.Construction (X .fst) using (total; Sq)
    module A = Adem.Construction (X .fst) using (action)
    module R = Emb.At X using (embed; faithful)
    module U = Unshifted.At X (Fin 5) Col.degree using (evaluate; comparison)
    module S = Shifted.At X (Fin 8) (EM.EMCoordinates.degree Third.coordinates) using (evaluate; comparison)
    module I = Input.At M.total A.action (Exp.At.double-zero (X .fst)) using (module J; module On)
    sq = CohomologySquares X
  module On (g : Col.E.Generators sq) where
    columns : Third.E.Generators (Gr.shift sq)
    columns j = Col.E.evaluate sq g (Family.expression (j .fst))
    private
      v : (j : Fin 5) → M.total .fst
      v j = R.embed (Col.degree j) .fst (g j)
      module P = I.On (v fzero) (v (fsuc fzero)) (v (fsuc (fsuc fzero))) (v (fsuc (fsuc (fsuc fzero)))) (v (fsuc (fsuc (fsuc (fsuc fzero)))))
      values : Fin 8 → M.total .fst
      values j = I.J.all-seconds .fst P.raw (j .fst)
      same : (j : Fin 8) → R.embed (suc (EM.EMCoordinates.degree Third.coordinates j)) .fst (columns j) ≡ values j
      same (0 , q) = U.comparison g Col.relation2
      same (1 , q) = U.comparison g Col.relation4
      same (2 , q) = U.comparison g Col.relation5
      same (3 , q) = U.comparison g Col.relation8
      same (4 , q) = U.comparison g Col.relation9
      same (5 , q) = U.comparison g Col.relation10
      same (6 , q) = U.comparison g Col.relation16
      same (7 , q) = U.comparison g Col.relation17
      same (suc (suc (suc (suc (suc (suc (suc (suc n))))))) , ())
    abstract
      closes : Third.E.evaluate (Gr.shift sq) columns Third.third ≡ 0ₕ∙ 76 {G = ℤ/2} {A = X}
      closes = R.faithful 76 _ (0ₕ∙ 76) (S.comparison columns Third.third
        ∙ cong (λ g′ → S.evaluate g′ Third.third) (funExt same)
        ∙ P.zero ∙ sym (IsGroupHom.pres1 (R.embed 76 .snd)))
