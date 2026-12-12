{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
-- Adapted from StemThree.LowRelationClosure for the seventh stem.
module StemSeven.HighRelationClosure where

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
import StemSeven.NinthRelation as Nine
import StemThree.LowSqCertificates as Cert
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
  abstract
    closes2 : W.E.evaluate shifted squares W.r2 ≡ 0ₕ∙ 22
    closes2 = E.faithful 22 _ _ (comparison W.r2 ∙ R₀.cancels 5 Cert.r2 Cert.cert-r2 ∙ sym (IsGroupHom.pres1 (E.embed 22 .snd)))
    closes4 : W.E.evaluate shifted squares W.r4 ≡ 0ₕ∙ 24
    closes4 = E.faithful 24 _ _ (comparison W.r4 ∙ R₀.cancels 5 Cert.r4 Cert.cert-r4 ∙ sym (IsGroupHom.pres1 (E.embed 24 .snd)))
    closes5 : W.E.evaluate shifted squares W.r5 ≡ 0ₕ∙ 25
    closes5 = E.faithful 25 _ _ (comparison W.r5 ∙ R₀.cancels 5 Cert.r5 Cert.cert-r5 ∙ sym (IsGroupHom.pres1 (E.embed 25 .snd)))
    closes9 : W.E.evaluate shifted squares W.r9 ≡ 0ₕ∙ 29
    closes9 = E.faithful 29 _ _ (comparison W.r9 ∙ R₀.cancels 5 Nine.certificate Nine.cancels ∙ sym (IsGroupHom.pres1 (E.embed 29 .snd)))
