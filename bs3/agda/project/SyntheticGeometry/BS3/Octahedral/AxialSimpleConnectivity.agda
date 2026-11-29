{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxialSimpleConnectivity where

-- Simple connectivity for the actual frame/mark diagram once its
-- produced polar charts are installed.  Connectedness, normal
-- generation and all loop relations are proved here; the displayed
-- chart and flagwise agreement arguments retain their geometric scope.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Pushout
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import SyntheticGeometry.LoopRelations
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.FramePlane
open import SyntheticGeometry.BS3.Polar.LoopLifting
open import SyntheticGeometry.BS3.TorsorFundamentalGroup
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as R
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Antipode
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.OrientedAxisLoops as O
import SyntheticGeometry.BS3.Octahedral.MarkedPoleCover as Pole
open import SyntheticGeometry.BS3.Octahedral.OrbitConnectivity

module FromCharts
  (ax : (T : R.Base) (i : R.Axes T)
    → PolarChart (R.FlagFamily T) (Antipode.reflection T .fst))
  (ends : (T : R.Base) (i : R.Axes T) → R.Signs T i ≃ (ax T i .fst .fst .fst)) where
  module P = Pole.Axis ax
  module E = P.Ends ends

  axial : F.Marks.Axial → Plane
  axial = polar-frame-plane .fst ∘ P.marked

  labels-connected : isConnectedFun 2 P.labels
  labels-connected = sign-classifier-connected P.labels
    (isConnectedRetractFromIso 2 (equivToIso E.all-orientations) O.oriented-connected)

  module Compatible (diagonal : F.Marks.DiagonalFrames → Plane)
    (compatible : (x : F.Marks.Flags) → axial (F.Marks.flag-axis x) ≡ diagonal (F.Marks.flag-diagonal x)) where

    project : F.Marks.OrbitOverlap → Plane
    project (inl x) = axial x
    project (inr y) = diagonal y
    project (push x i) = compatible x i

    GeometricTotal : Type₁
    GeometricTotal = Pushout project F.Marks.forget-marks

    module At (t : F.FramesAt R.origin) where
      module B = O.Based t

      axis₀ : F.Marks.Axial
      axis₀ = P.forget B.m

      d : F.Marks.OrbitOverlap
      d = inl axis₀

      relations : (Z : Type₁) → isGroupoid Z → (g : Plane → Z) → (h : F.Frames → Z)
        → ((x : F.Marks.OrbitOverlap) → g (project x) ≡ h (F.Marks.forget-marks x))
        → (((p : project d ≡ project d) → cong g p ≡ refl)
          × ((p : F.Marks.forget-marks d ≡ F.Marks.forget-marks d) → cong h p ≡ refl))
      relations Z hz g h b = left-kill , right-kill
        where
        on-paths = group-action-on-paths h B.w

        oriented-kill : (p : B.m ≡ B.m)
          → on-paths .fst ST.∣ cong fst p ∣₂ ≡ ST.∣ refl ∣₂
        oriented-kill p = cong ST.∣_∣₂
          (carry-null (λ y → b (inl (P.forget y))) p
            (oriented-map-kills hz (P.marked ∘ P.forget) E.orient
              (g ∘ polar-frame-plane .fst) B.m p))

        right-kill : (q : B.w ≡ B.w) → cong h q ≡ refl
        right-kill q = cong (ST.rec (hz _ _) (idfun _))
          (B.oriented-stabilizer-normally-generates on-paths oriented-kill ST.∣ q ∣₂)

        axis-kill : (p : axis₀ ≡ axis₀)
          → cong (g ∘ polar-frame-plane .fst) (cong P.marked p) ≡ refl
        axis-kill p = carry-null (λ x → sym (b (inl x))) p (right-kill (cong fst p))

        left-kill : (q : axial axis₀ ≡ axial axis₀) → cong g q ≡ refl
        left-kill = equivalence-detects-killing polar-frame-plane (P.marked axis₀) g
          (sign-surjective-kills hz P.marked labels-connected
            (g ∘ polar-frame-plane .fst) axis₀ axis-kill)

      simply-connected-at : isConnected 3 GeometricTotal
      simply-connected-at = PushoutRelations.simply-connected d project F.Marks.forget-marks
        overlap-connected plane-connected F.frames-connected relations

    geometric-simply-connected : isConnected 3 GeometricTotal
    geometric-simply-connected = PT.rec isPropIsContr At.simply-connected-at
      (Trunc.rec (isProp→isSet PT.squash₁) PT.∣_∣₁ (F.frames-at-connected R.origin .fst))
