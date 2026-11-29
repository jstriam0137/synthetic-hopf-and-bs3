{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FrameOrientation where

-- The orientation on the actual frame-direction family.  Its integral
-- degree component is produced from the positive moving chambers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.S1 using (S¹)
import SyntheticGeometry.BS3.AxisFrames as Frames
import SyntheticGeometry.BS3.FrameOrientation as Orientation
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as A
import SyntheticGeometry.BS3.Octahedral.RotationDegree as Degree

degree : (T : C.Base) → ∥ (C.FlagFamily T → Orientation.SpinCoefficient) ∥ 2
degree = Degree.component ∣_∣ₕ

charts : (T : C.Base) → PT.∥ Σ[ e ∈ C.FlagFamily T ≃ S₊ 2 ]
  degree T ≡ ∣ ∣_∣ₕ ∘ e .fst ∣ₕ ∥₁
charts = Degree.component-charts ∣_∣ₕ

module Oriented (T : C.Base) = Orientation.FromDegree (C.FlagFamily T)
  (A.reflection T .fst) (degree T) (charts T)

direction-orientation : (T : C.Base) (x : C.FlagFamily T)
  → ST.∥ S¹ ≃ Frames.Intrinsic.Direction (A.reflection T .fst) x ∥₂
direction-orientation = Oriented.direction-orientation
