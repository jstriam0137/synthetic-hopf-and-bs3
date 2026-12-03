{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17ThirdFromDegree32 where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.DyadicSpanReflection as Span
import HopfInvariantOne.Geometry.Degree16UniversalDescent as D
import HopfInvariantOne.Geometry.Degree17SingleEMSpan as Need
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17SecondLayerEquations as Eq
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRelationStage as Eight
import HopfInvariantOne.Geometry.Degree17ThirdFromUniversalSquares as Third
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq

regrade : {d : ℕ} → Span.E.Term d → Col.E.Term (59 + d)
regrade Span.E.zero-term = Col.E.zero-term
regrade (Span.E.generator j) = Col.E.generator j
regrade (Span.E.sum t v) = Col.E.sum (regrade t) (regrade v)
regrade (Span.E.square i t) = Col.E.square i (regrade t)

private
  K = EM∙ ℤ/2 60
  M = R.CohomologySquares K
  N = Span.shiftBy 60 M
  u = ST.∣ idfun∙ K ∣₂
  g = Eq.At.squares K u
  h = Span.At.generators N (D.root 60)
  agrees : {d : ℕ} (t : Span.E.Term d) → Col.E.evaluate (Gr.shift M) g (regrade t) ≡ Span.E.evaluate N h t
  agrees Span.E.zero-term = refl
  agrees (Span.E.generator j) = cong (Sq.SqRed⁺ 60 (suc (Five.shift j))) (sym (transportRefl u))
  agrees {d} (Span.E.sum t v) = cong₂ (AbGroupStr._+_ (coHomRedGr (60 + d) ℤ/2 K .snd)) (agrees t) (agrees v)
  agrees (Span.E.square {d} i t) = cong (Sq.SqRed⁺ (60 + d) i) (agrees t)
abstract
  degree32-suffices : D.Covers 16 → Need.SingleEMSpan
  degree32-suffices low x = PT.map (λ { (t , p) → regrade t , agrees t ∙ p }) (D.cutoff low x)
module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.Next.R.RealizationData r) where
  abstract
    terminal : D.Covers 16 → PT.∥ Third.At.Terminal r s ∥₁
    terminal low = Third.At.from-universal r s (degree32-suffices low)
