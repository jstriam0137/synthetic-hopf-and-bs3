{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.OrbitConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.Join as Join
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.BS3.AxisFrames using (connected-sigma)
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.Polar.SignDetection using (plane-fibre-connected)
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as R
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F

two-point-sets-connected : isConnected 2 TwoPointSets
two-point-sets-connected .fst = ∣ two-point-origin ∣ₕ
two-point-sets-connected .snd = Trunc.elim
  (λ z → isOfHLevelPath 2 (Trunc.isOfHLevelTrunc 2) _ _)
  (λ T → PT.rec (Trunc.isOfHLevelTrunc 2 _ _)
    (λ e → cong ∣_∣ₕ (sym (Σ≡Prop (λ _ → PT.squash₁) (ua e)))) (T .snd))

plane-connected : isConnected 2 Plane
plane-connected = connected-sigma plane-family 2 two-point-sets-connected
  (λ T → isConnectedSubtr 2 1 (plane-fibre-connected T))

private
  join-connected-at : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'}
    → X → Y → isConnected 2 (Join.join X Y)
  join-connected-at {X = X} {Y = Y} x₀ y₀ = ∣ Join.inl x₀ ∣ₕ , Trunc.elim
    (λ z → isOfHLevelPath 2 (Trunc.isOfHLevelTrunc 2) _ _) paths
    where
    paths : (z : Join.join X Y) → ∣_∣ₕ {n = 2} (Join.inl x₀) ≡ ∣ z ∣ₕ
    paths (Join.inl x) = cong ∣_∣ₕ (Join.push x₀ y₀ ∙ sym (Join.push x y₀))
    paths (Join.inr y) = cong ∣_∣ₕ (Join.push x₀ y)
    paths (Join.push x y i) = isProp→PathP
      (λ j → Trunc.isOfHLevelTrunc 2 ∣ Join.inl x₀ ∣ₕ ∣ Join.push x y j ∣ₕ)
      (paths (Join.inl x)) (paths (Join.inr y)) i

  axes-inhabited : (U : R.Base) → PT.∥ R.Axes U ∥₁
  axes-inhabited U = PT.map (λ e → invEq e A.z-axis) (R.axes-locally U)

  diagonals-inhabited : (U : R.Base) → PT.∥ O.Diagonals U ∥₁
  diagonals-inhabited U = PT.map (λ e → invEq e O.main-diagonal) (O.diagonals-locally U)

incidence-connected : (w : F.Frames) → isConnected 2 (F.Marks.IncidenceGraph w)
incidence-connected w = PT.rec isPropIsContr
  (λ a → PT.rec isPropIsContr (join-connected-at a) (diagonals-inhabited (w .fst)))
  (axes-inhabited (w .fst))

forget-marks-connected : isConnectedFun 2 F.Marks.forget-marks
forget-marks-connected w = isConnectedRetractFromIso 2
  (equivToIso (F.Marks.incidence-fiber w)) (incidence-connected w)

overlap-connected : isConnected 2 F.Marks.OrbitOverlap
overlap-connected = isConnectedRetractFromIso 2 (equivToIso F.Marks.overlap-coordinate-equiv)
  (connected-sigma F.Marks.IncidenceGraph 2 F.frames-connected incidence-connected)
