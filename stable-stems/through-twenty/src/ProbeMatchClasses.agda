{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeMatchClasses where

-- Separate the integral and mod-two inputs of the double-loop
-- comparison. The axis marking removes the second summand in
-- degree 51. Projective restriction kills the other two even
-- degree ambiguities on the integral factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open IsGroupHom
open import TowerProbe using (v; x)
open import ProbeWideMark using (to-U)
open import ProbeWideTail using (line; rows)
open import PointwiseProbeNull using (module P)
import ProbeComparisonRange as Range
import ProbeComparisonProduct as Product
import ProbeComparisonRanks as Ranks
import ProbeIntegralEquation
import ProbeProjectiveRestriction as Test
open import TowerProbeTests using (module FirstTest)

import ProbeMatchReduction as R
open R public using (p; q; i; j)
X = x ∘∙ P.project
V = v ∘∙ P.project
r : Test.W′ →∙ FirstTest.X
r = (λ w → snd (fst w)) , refl
private
  abstract
    e : SqRed⁺ 51 1 ∣ X ∣₂ ≡ 0ₕ∙ 52
    e = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl)
      ∙ cong (coHomFun∙ 52 P.project) ProbeIntegralEquation.first ∙ pres1 (snd (coHomHom∙ 52 P.project))
open R.Over to-U line X V (λ _ → refl) (λ w → sym (rows w (0 , tt))) e
  Test.restrict r Test.a (λ _ → refl) public using (χ; Y; fourth; low; middle; next; first-thin; last-thin)
