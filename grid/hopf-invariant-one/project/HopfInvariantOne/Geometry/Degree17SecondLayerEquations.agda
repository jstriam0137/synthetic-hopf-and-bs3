{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17SecondLayerEquations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Embed
import HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal as Total
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Algebra.Cutoff17SecondRelationWords as Formal

module At (X : Pointed₀) (u : coHomRed 60 ℤ/2 X) where
  private
    module M = Ops.Construction (X .fst) using (total; Sq)
    module A = Adem.Construction (X .fst) using (action)
    module T = Total.At X (Fin 5) Col.degree using (evaluate; comparison)
    module E = Embed.At X using (embed; square; faithful)
    module C = Formal.At M.total A.action (Exp.At.double-zero (X .fst)) (E.embed 60 .fst u)
    shifted = Gr.shift (CohomologySquares X)
  squares : Col.E.Generators shifted
  squares j = SqRed⁺ 60 (suc (Five.shift j)) u
  private
    comparison : {d : ℕ} (t : Col.E.Term d) → E.embed (suc d) .fst (Col.E.evaluate shifted squares t)
      ≡ T.evaluate (λ j → M.Sq (suc (Five.shift j)) .fst (E.embed 60 .fst u)) t
    comparison t = T.comparison squares t ∙ cong (λ g → T.evaluate g t) (funExt λ j → E.square 60 (suc (Five.shift j)) u)

  closes2 : Col.E.evaluate shifted squares Col.relation2 ≡ 0ₕ∙ 62
  closes2 = E.faithful 62 _ (0ₕ∙ 62) (comparison Col.relation2 ∙ C.relation2 ∙ sym (IsGroupHom.pres1 (E.embed 62 .snd)))

  closes4 : Col.E.evaluate shifted squares Col.relation4 ≡ 0ₕ∙ 64
  closes4 = E.faithful 64 _ (0ₕ∙ 64) (comparison Col.relation4 ∙ C.relation4 ∙ sym (IsGroupHom.pres1 (E.embed 64 .snd)))

  closes5 : Col.E.evaluate shifted squares Col.relation5 ≡ 0ₕ∙ 65
  closes5 = E.faithful 65 _ (0ₕ∙ 65) (comparison Col.relation5 ∙ C.relation5 ∙ sym (IsGroupHom.pres1 (E.embed 65 .snd)))

  closes8 : Col.E.evaluate shifted squares Col.relation8 ≡ 0ₕ∙ 68
  closes8 = E.faithful 68 _ (0ₕ∙ 68) (comparison Col.relation8 ∙ C.relation8 ∙ sym (IsGroupHom.pres1 (E.embed 68 .snd)))

  closes9 : Col.E.evaluate shifted squares Col.relation9 ≡ 0ₕ∙ 69
  closes9 = E.faithful 69 _ (0ₕ∙ 69) (comparison Col.relation9 ∙ C.relation9 ∙ sym (IsGroupHom.pres1 (E.embed 69 .snd)))

  closes10 : Col.E.evaluate shifted squares Col.relation10 ≡ 0ₕ∙ 70
  closes10 = E.faithful 70 _ (0ₕ∙ 70) (comparison Col.relation10 ∙ C.relation10 ∙ sym (IsGroupHom.pres1 (E.embed 70 .snd)))

  closes16 : Col.E.evaluate shifted squares Col.relation16 ≡ 0ₕ∙ 76
  closes16 = E.faithful 76 _ (0ₕ∙ 76) (comparison Col.relation16 ∙ C.relation16 ∙ sym (IsGroupHom.pres1 (E.embed 76 .snd)))

  closes17 : Col.E.evaluate shifted squares Col.relation17 ≡ 0ₕ∙ 77
  closes17 = E.faithful 77 _ (0ₕ∙ 77) (comparison Col.relation17 ∙ C.relation17 ∙ sym (IsGroupHom.pres1 (E.embed 77 .snd)))
