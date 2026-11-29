{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ActualSpinFrames where

-- The norm component in the spin-frame construction is produced from
-- the literal signed antipode.  No frame kernel, frame truncation bound,
-- or separate sphere probe is an input to this specialization.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
import Cubical.ZCohomology.Properties as Integral
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as A
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.FrameOrientation as O
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K
import SyntheticGeometry.BS3.LowerGeometry.SpinFrameModel as Model
import SyntheticGeometry.BS3.LowerGeometry.SpinFrameLoops as Loops
import SyntheticGeometry.BS3.LowerGeometry.SpinNorm as Norm
import SyntheticGeometry.BS3.LowerGeometry.ActualSignedCancellation as Signed

private
  coefficient-loops-connected : isConnected 2 (typ (Ω (coHomK-ptd 3)))
  coefficient-loops-connected = isConnectedPath 2
    (isConnectedSubtr 3 1 (Integral.isConnectedKn 2)) _ _

  module Cancellation = Signed.LoopTarget (coHomK-ptd 3) coefficient-loops-connected
    using (actual-sum-null)

module At (U : C.Base) where
  zero : C.FlagFamily U → K.K
  zero _ = K.point
  norm : (C.FlagFamily U → K.K) → C.FlagFamily U → K.K
  norm f x = f x +ₖ f (A.reflection U .fst x)

  abstract
    norm-null : (f : C.FlagFamily U → K.K) → PT.∥ norm f ≡ zero ∥₁
    norm-null = Norm.Norm.norm-null (C.FlagFamily U) (A.reflection U .fst)
      (Cancellation.actual-sum-null U)

    norm-component : Tr.map norm (O.degree U) ≡ Tr.∣ zero ∣ₕ
    norm-component = Norm.Norm.norm-component (C.FlagFamily U) (A.reflection U .fst)
      (Cancellation.actual-sum-null U) (O.degree U)

  module Spin = Model.Sphere.Data (C.FlagFamily U) (A.reflection U .fst)
    (F.sphere-connected U) (O.degree U) (O.charts U) norm-component
    using (Lifts; Total; frames-equivalence; lifts-groupoid; lifts-loops;
      hopf-spheres; projection-connected; frames-two-type-is-groupoid)

  module LoopCount = Loops.Sphere.Produced (C.FlagFamily U) (A.reflection U .fst)
    (F.sphere-connected U) (O.degree U) (O.charts U) norm-component using (frame-pi-two)

  frames-two-type-is-groupoid : isGroupoid (Tr.∥ F.FramesAt U ∥ 4)
  frames-two-type-is-groupoid = Spin.frames-two-type-is-groupoid

  local-pi-two : (t : F.FramesAt U) → PT.∥ πGr 0 (F.FramesAt U , t) .fst ≃ Bool ∥₁
  local-pi-two = LoopCount.frame-pi-two

abstract
  local-two-type-is-groupoid : (U : C.Base) → isGroupoid (Tr.∥ F.FramesAt U ∥ 4)
  local-two-type-is-groupoid = At.frames-two-type-is-groupoid

  local-pi-two : (U : C.Base) (t : F.FramesAt U)
    → PT.∥ πGr 0 (F.FramesAt U , t) .fst ≃ Bool ∥₁
  local-pi-two = At.local-pi-two

-- Truncation commutes with a family over a groupoid sufficiently far
-- to preserve this bound; the construction retains the actual base.
truncated-family-groupoid : {ℓ ℓ' : Level} {B : Type ℓ} (E : B → Type ℓ')
  → isGroupoid B → ((b : B) → isGroupoid (Tr.∥ E b ∥ 4))
  → isGroupoid (Tr.∥ Σ B E ∥ 4)
truncated-family-groupoid E base local = isOfHLevelRespectEquiv 3
  (invEquiv (compEquiv (isoToEquiv (Tr.truncOfΣIso 4))
    (Tr.truncIdempotent≃ 4 (isOfHLevelSuc 3 (isGroupoidΣ base local)))))
  (isGroupoidΣ base local)

abstract
  frames-two-type-is-groupoid : isGroupoid (Tr.∥ F.Frames ∥ 4)
  frames-two-type-is-groupoid = truncated-family-groupoid F.FramesAt C.base-groupoid
    local-two-type-is-groupoid
