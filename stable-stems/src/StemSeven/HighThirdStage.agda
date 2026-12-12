{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HighThirdStage where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import StemSeven.HighObservationExpressions as W

private
  module HighSyzygyClosure where
    -- Adapted from StemThree.LowSyzygyClosure for the seventh stem.

    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
    open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
    import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Embed
    import HopfInvariantOne.Geometry.ExpressionsIntoTotal as Unshifted
    import HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal as Shifted
    import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
    import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
    import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
    import StemSeven.TenthSyzygy as Cert

    module At (X : Pointed₀) (g : W.E.Generators (R.CohomologySquares X)) where
      private
        module M = Ops.Construction (X .fst) using (total; Sq)
        module A = Adem.Construction (X .fst) using (action)
        module H = AbGroupStr (M.total .snd)
        open H using (_+_; 0g; +IdR; +IdL; +Assoc; +Comm)
        module C = Cert.At M.total A.action (Exp.At.double-zero (X .fst))
        module E = Embed.At X using (embed; faithful)
        module T = Unshifted.At X (Fin 4) (EMCoordinates.degree W.first)
        module S = Shifted.At X (Fin 4) (EMCoordinates.degree W.second)
        cohom = R.CohomologySquares X
        v : Fin 4 → M.total .fst
        v j = E.embed (EMCoordinates.degree W.first j) .fst (g j)
        a = v fzero
        b = v (fsuc fzero)
        c = v (fsuc (fsuc fzero))
        d = v W.i₈
        module Law = C.On a b c d
        open Law using (t2; t4; t5; t9)
      columns : W.T.Generators (Gr.shift cohom)
      columns j = W.E.evaluate cohom g (W.relation j)
      private
        total-values : Fin 4 → M.total .fst
        total-values (0 , _) = t2
        total-values (1 , _) = t4
        total-values (2 , _) = t5
        total-values (suc (suc (suc _)) , _) = t9
        same : (j : Fin 4) → E.embed (suc (EMCoordinates.degree W.second j)) .fst (columns j) ≡ total-values j
        same (0 , _) = T.comparison g W.r2
        same (1 , _) = T.comparison g W.r4
        same (2 , _) = T.comparison g W.r5
        same (suc (suc (suc _)) , _) = T.comparison g W.r9
      abstract
        closes : W.T.evaluate (Gr.shift cohom) columns W.third ≡ 0ₕ∙ 29
        closes = E.faithful 29 _ _ (S.comparison columns W.third
          ∙ cong (λ p → S.evaluate p W.third) (funExt same)
          ∙ Law.closes ∙ sym (IsGroupHom.pres1 (E.embed 29 .snd)))

-- Adapted from StemThree.LowThirdStage for the seventh stem.

-- The remaining geometric input is degree-28 surjectivity of the
-- quotient pullback on the first layer.
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.FiniteEMGeneratorRealization as Real
import StemSeven.HighFirstStage as First
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import StemSeven.HighSecondStage as Second

module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r) where
  module F = First.Stage.R.Chosen r
  module S = Second.At r
  module G = S.Stage.R.Chosen s
  module D = S.Stage.Chosen s
  module Z = HighSyzygyClosure.At F.C.Cofiber F.layer-generator
  z : coHomRed 28 ℤ/2 G.C.Cofiber
  z = W.T.evaluate (R.CohomologySquares G.C.Cofiber) G.layer-generator W.third
  restriction : coHomRed 28 ℤ/2 F.S.next
  restriction = coHomFun∙ 28 G.C.quotient z
  closes : LES.Sequence.connecting F.S.projection ℤ/2 28 .fst restriction ≡ 0ₕ∙ 29
  closes = D.differential-on-expression W.third ∙ Z.closes

  Span28 : Type₀
  Span28 = isSurjective (coHomHom∙ {G = ℤ/2} 28 F.C.quotient)
  module Realize (span : Span28) where
    restriction-zero : restriction ≡ 0ₕ∙ 28
    restriction-zero = LES.Sequence.connecting-injective-if-quotient-surjective
      F.S.projection ℤ/2 28 span restriction closes
    one : EM.EMCoordinates
    one .EM.EMCoordinates.count = 1
    one .EM.EMCoordinates.degree _ = 27
    module Last where
      RealizationData : Type₀
      RealizationData = Σ[ observations ∈ EM.Observations G.S.next one ]
        ((j : Fin 1) → LES.Sequence.connecting G.S.projection ℤ/2 27 .fst
          ST.∣ observations j ∣₂ ≡ z)
      abstract
        merely-realize : PT.∥ RealizationData ∥₁
        merely-realize = Real.GeneratorStep.merely-realize {A = G.S.next} {B = F.S.next}
          G.S.projection one (λ _ → z) (λ _ → restriction-zero)
    exists : PT.∥ Last.RealizationData ∥₁
    exists = Last.merely-realize
