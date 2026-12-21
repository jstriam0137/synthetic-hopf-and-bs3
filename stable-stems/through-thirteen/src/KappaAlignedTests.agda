{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaAlignedTests where

-- The two-cell tests for the ν, η and degree-two attachments. The
-- second and third attachments arise after one and two suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Order using (≤-refl; <→≢; suc-≤-suc; zero-≤)
import Cubical.Data.Int.Properties
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Degree using (degreeSusp) renaming (degree to deg)
open import Cubical.HITs.Susp.Base using (suspFun; suspFun∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.DegreeTwoSquareDetection as Double
open import HopfProducts using (module Suspensions)
import NuBar
open NuBar.Detection using (module E; module W)
import CayleyDicksonPointedProjection as Hopf
import StemThree.SphereThomSqFour as Thom
open import LowProducts using (ν; η)
open import EpsilonNu using (ν₂₆)
open import JoinInterchange using (normalize-many)
open import SuspensionComposition using (module Along)
open import ConeSquareTransfer using (Detects; bottom)
open S using (∣_∣₂)

η₃₀ = suspFun∙ (fst (η 26))
two = suspFun∙ (fst (suspFun∙ (fst (degree 29 2))))

private
  module N = Suspensions 3 Hopf.projection-pointed
  module Q = Hopf.Q.Hopf.Uniform
  module V = N.S.Square 4 4 ≤-refl (Thom.Family.witness Q.family Q.northChart Q.totalEquiv)
  module A = GroupStr (snd (π'Gr 29 (S₊∙ 30)))
  off = Sphere.Initial.other-degree

  abstract
    pinch : ∣ degree 29 2 ∣₂ ≡ ∣ Double.doubling 29 ∣₂
    pinch = sym (pinchMultiple-class 29 2 (idfun∙ (S₊∙ 30))) ∙
      cong (∣ idfun∙ (S₊∙ 30) ∣₂ A.·_) (A.·IdR ∣ idfun∙ (S₊∙ 30) ∣₂)

    twice : deg 32 (fst two) ≡ pos 2
    twice = sym (degreeSusp 31 (suspFun (fst (degree 29 2)))) ∙ sym (degreeSusp 30 (fst (degree 29 2)))
      ∙ T.rec (Cubical.Data.Int.Properties.isSetℤ _ _) (λ e →
        cong (λ u → deg 30 (fst u)) e ∙ Double.degree-two 29)
        (Iso.fun (S.PathIdTrunc₀Iso {a = degree 29 2} {b = Double.doubling 29}) pinch)

    nu : Witness (cofib∙ (fst ν₂₆)) 26 4 (V.bound 22)
    nu = subst (λ u → Witness (cofib∙ (fst u)) 26 4 (V.bound 22))
      (cong (Along.ordinary 9 6 19) (N.agrees 2) ∙ normalize-many 9 6 19 (ν 2)) (V.persists 22)

    eta : Witness (cofib∙ (fst η₃₀)) 30 2 (W.bound 28)
    eta = subst (λ u → Witness (cofib∙ (fst (suspFun∙ (fst u)))) 30 2 (W.bound 28))
      (E.agrees 26) (W.persists 28)

abstract
  four : Detects 26 4 (PointedArrow.Cofiber ν₂₆)
  four = bottom 24 28 4 (3 , refl) (V.bound 22) ν₂₆ (off 28 24 (<→≢ (3 , refl))) T.∣ nu ∣₁

  second : Detects 30 2 (PointedArrow.Cofiber η₃₀)
  second = bottom 28 30 2 (1 , refl) (W.bound 28) η₃₀ (off 30 28 (<→≢ (1 , refl))) T.∣ eta ∣₁

  one : Detects 32 1 (PointedArrow.Cofiber two)
  one = bottom 30 31 1 ≤-refl (suc-≤-suc zero-≤) two (off 31 30 (<→≢ (0 , refl)))
    (Double.all-degree-two 31 (fst two) twice)
