{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17ThirdFromUniversalSquares where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRelationStage as Eight
import HopfInvariantOne.Geometry.Degree17FiniteThirdRealization as Third
import HopfInvariantOne.Geometry.Degree17SingleEMSpan as Single
import HopfInvariantOne.Geometry.Degree17AntecedentFromLayer as Ante
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as One
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree16TwelveWordRead as Words
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.Next.R.RealizationData r) where
  private
    module E = Eight.At.Next.R.Chosen r s using (module S)
    module Q = Third.At r s using (CoversAntecedent; third; module Given)
    module D = LES.Sequence E.S.projection ℤ/2 74 using (connecting)
    K = EM∙ ℤ/2 60
    module W = Words.At K ST.∣ idfun∙ K ∣₂ using (Covers; from-twelve)
  Terminal = Σ[ obs ∈ EM.Observations E.S.next One.coordinates ] ((j : Fin 1) → D.connecting .fst ST.∣ obs j ∣₂ ≡ Q.third)
  private
    covers : Single.SingleEMSpan → Q.CoversAntecedent
    covers span y _ = Ante.At.covers r (Single.suffices span) y
  abstract
    from-universal : Single.SingleEMSpan → PT.∥ Terminal ∥₁
    from-universal span = Q.Given.exists (covers span)
    from-twelve : W.Covers → PT.∥ Terminal ∥₁
    from-twelve enough = from-universal (W.from-twelve enough)
