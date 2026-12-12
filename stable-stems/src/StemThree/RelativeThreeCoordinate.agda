{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.RelativeThreeCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import RelativeMixedCup as Cup
import RelativeMixedDegree as Pair
import RelativeMeasuredCorrection as Measure
import UndoubledThirdJamesLift as Lift
import ThirdAttachingDegreeThree as Three
import RelativeCoverDegree as Cal
import RelativeFiveSphereCover as S
import JamesRimFiniteStage as Fin
import StemThree.MeasuredCyclicThree as Arithmetic

module A = Arithmetic.Groups Measure.G Measure.U (π'Gr 4 Fin.three)
  Measure.axis Measure.erase Cal.degree ST.∣ S.spherical-cover ∣₂ Cal.degree-cover

-- A class of relative coordinate exactly +3 which is erased in J3.
-- This is stronger, for the counting argument, than a separate
-- 3-times correction for each given input v.
relative-three : PT.∥ Σ[ k0 ∈ fst Measure.G ]
  (fst Measure.erase k0 ≡ GroupStr.1g (snd (π'Gr 4 Fin.three))) ×
  (fst (fst Cal.degree) (fst Measure.axis k0) ≡ pos 3) ∥₁
relative-three = PT.rec2 PT.squash₁ choose Lift.pointed-attaching-lift Cup.relative-mixed-map
  where
  choose : Lift.PointedLift → (Σ[ h ∈ Cup.Trivialization ] Cup.Extension h) → PT.∥ Σ[ k0 ∈ fst Measure.G ]
    (fst Measure.erase k0 ≡ GroupStr.1g (snd (π'Gr 4 Fin.three))) ×
    (fst (fst Cal.degree) (fst Measure.axis k0) ≡ pos 3) ∥₁
  choose (f , over , null) (h , ext) =
    A.Measured.three-coordinate ST.∣ f ∣₂ (cong ST.∣_∣₂ null) (Pair.pairing (fst ext))
      (Three.attaching-degree-three f (λ s → cong (λ a → fst a s) over) h ext)
