{-# OPTIONS --safe --cubical --lossy-unification #-}
module StemSeven.SecondClass where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import StemSeven.NinthRelation as W

private
  module NinthClosure where
    -- Adapted from StemThree.LowRelationClosure for the seventh stem.

    open import Cubical.Foundations.Pointed
    open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
    import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
    import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
    import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Embed
    import HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal as Total
    import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
    import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
    import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
    import HopfInvariantOne.Algebra.AdemWordCancellation as C

    module At (X : Pointed₀) (u : coHomRed 9 ℤ/2 X) where
      private
        module M = Ops.Construction (X .fst) using (total; Sq)
        module A = Adem.Construction (X .fst) using (action)
        module E = Embed.At X using (embed; square; faithful)
        module T = Total.At X (Fin 4) (EMCoordinates.degree W.first) using (evaluate; comparison)
        module R₀ = C.At.With M.total A.action (Exp.At.double-zero (X .fst)) (E.embed 9 .fst u)
        shifted = Gr.shift (R.CohomologySquares X)
      squares : W.E.Generators shifted
      squares j = Sq.SqRed⁺ 9 (suc (W.offset (j .fst))) u
      private
        comparison : {d : ℕ} (t : W.E.Term d) → E.embed (suc d) .fst (W.E.evaluate shifted squares t)
          ≡ T.evaluate (λ j → M.Sq (suc (W.offset (j .fst))) .fst (E.embed 9 .fst u)) t
        comparison t = T.comparison squares t ∙ cong (λ g → T.evaluate g t)
          (funExt λ j → E.square 9 (suc (W.offset (j .fst))) u)
      abstract
        closes : W.E.evaluate shifted squares W.r9 ≡ 0ₕ∙ 18
        closes = E.faithful 18 _ _
          (comparison W.r9 ∙ R₀.cancels 5 W.certificate W.cancels
            ∙ sym (IsGroupHom.pres1 (E.embed 18 .snd)))

-- Adapted from StemThree.LowSecondCycles for the seventh stem.

open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import StemSeven.SquareObservations as First
import Cubical.HITs.PropositionalTruncation as PT

module At (r : First.Stage.R.RealizationData) where
  module G = First.Stage.R.Chosen r
  module F = First.I
  module D = First.Stage.Chosen r using (differential-on-expression)
  module E = NinthClosure.At F.C.Cofiber First.u
  cohom : Gr.SquareGroups
  cohom = Real.CohomologySquares G.C.Cofiber
  boundary : coHomRed 17 ℤ/2 G.C.Cofiber
  boundary = W.E.evaluate cohom G.layer-generator W.r9

  private
    module Initial = LES.Sequence F.S.projection ℤ/2 17
    abstract
      closes : Initial.connecting .fst (coHomFun∙ 17 G.C.quotient boundary) ≡ 0ₕ∙ 18
      closes = D.differential-on-expression W.r9 ∙ E.closes

      cycle : coHomFun∙ 17 G.C.quotient boundary ≡ 0ₕ∙ 17
      cycle = Initial.connecting-injective-if-restriction-zero (F.restriction-zero 17)
        (coHomFun∙ 17 G.C.quotient boundary) closes

  module L = LES.Sequence G.S.projection ℤ/2 16
  Realization = Σ[ x ∈ coHomRed 16 ℤ/2 G.S.next ] (L.connecting .fst x ≡ boundary)
  abstract
    exists : PT.∥ Realization ∥₁
    exists = L.kernel-quotient-image-connecting boundary cycle
