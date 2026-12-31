{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationNormalization where

-- A specified change of the three middle coordinates. It preserves
-- the equations in degrees 53, 55 and 60, and makes every ambiguity
-- from H⁵⁹(M) invisible to the character on the comparison fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import AdamsTerms using (H)
open import ProbeRotationColumns using (M; entry)
open import ProbeWideMark using (W; character; π; kills)
open import ProbeComparisonEntries using (α; ν)
import ProbeRotationAxes as D
import ProbeRotationSignals
import ProbeRotationAdjustment

private
  a = Sq⁺∙ 51 1 ∘∙ (ν ∘∙ π)
  b = Sq⁺∙ 51 2 ∘∙ (α ∘∙ π)
  c = Sq⁺∙ 52 2 ∘∙ a
  module A = ProbeRotationAdjustment.Over.With W character kills a b c
    D.low₂ D.low₃ D.first₃ D.second₃ D.zero₄ D.live₂ D.live₃ D.live₄ D.live₄₁ using (module On)

module On (u : W →∙ M) where
  private module U = A.On u using (adjusted; first; second; third; vanishes; z)
  open U public using (adjusted; first; second; third)
  abstract
    vanishes : SqRed⁺ 52 1 (coHomFun∙ 52 u ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53 →
      SqRed⁺ 53 2 (coHomFun∙ 53 u ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55 →
      (w : fst (H M 59)) → fst character (coHomFun∙ 59 adjusted w) ≡ false
    vanishes p q = U.vanishes p q (ProbeRotationSignals.all ∣ U.z ∣₂)
