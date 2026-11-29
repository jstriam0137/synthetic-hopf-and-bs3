{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.Octahedral.SmallMarkedBaseLoops where

-- The finite stabilizers classify the actual untruncated loop types of
-- the oriented-pole and common-mark bases.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (isSetBool)
import Cubical.Data.SumFin as SF
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.FiniteCheck as FC
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.OrientedAxisLoops as Oriented
import SyntheticGeometry.BS3.LowerGeometry.MarkedConnectivity as Connected
import SyntheticGeometry.BS3.TorsorFundamentalGroup as Fundamental
import SyntheticGeometry.Octahedral.SmallRotationStabilizers as Finite
import SyntheticGeometry.BS3.FiberLoopCount as Count

module Read = Fundamental.Reader R.rotation-group using (turn-equiv)

module Coordinates (M : C.Base → Type₀) {V : Type₀} (coordinate : M C.origin ≃ V)
  (act : R.Rotation → V → V)
  (monodromy : (r : R.Rotation) (m : M C.origin)
    → coordinate .fst (subst M (C.T.turn r) m) ≡ act r (coordinate .fst m)) where

  loops : (m : M C.origin)
    → Path (Σ C.Base M) (C.origin , m) (C.origin , m)
      ≃ (Σ[ r ∈ R.Rotation ] act r (coordinate .fst m) ≡ coordinate .fst m)
  loops m = compEquiv (invEquiv (ΣPathTransport≃PathΣ (C.origin , m) (C.origin , m)))
    (compEquiv (invEquiv (Σ-cong-equiv-fst Read.turn-equiv))
      (Σ-cong-equiv-snd (λ r → compEquiv (congEquiv coordinate)
        (compPathlEquiv (sym (monodromy r m))))))

  at-coordinate : (v : V)
    → Path (Σ C.Base M) (C.origin , invEq coordinate v) (C.origin , invEq coordinate v)
      ≃ (Σ[ r ∈ R.Rotation ] act r v ≡ v)
  at-coordinate v = compEquiv (loops (invEq coordinate v))
    (substEquiv (λ v → Σ[ r ∈ R.Rotation ] act r v ≡ v) (secEq coordinate v))

module Pole = Coordinates C.Vertices C.vertices-at-origin R.act C.vertex-monodromy
  using (at-coordinate)

pole-origin-four : Path Oriented.BasedMarks (C.origin , Oriented.chosen) (C.origin , Oriented.chosen)
  ≃ SF.Fin 4
pole-origin-four = compEquiv (Pole.at-coordinate Finite.pole) Finite.pole-four

pole-four : (m : Oriented.BasedMarks) → PT.∥ (m ≡ m) ≃ SF.Fin 4 ∥₁
pole-four m = Tr.rec PT.squash₁
  (λ p → subst (λ m → PT.∥ (m ≡ m) ≃ SF.Fin 4 ∥₁) p PT.∣ pole-origin-four ∣₁)
  (isConnectedPath 1 Oriented.connected-marks (C.origin , Oriented.chosen) m .fst)

Both : C.Base → Type₀
Both U = C.Axes U × O.Diagonals U
FlagBase : Type₁
FlagBase = Σ C.Base Both
flag-coordinate : Both C.origin ≃ (A.Axis × O.Diagonal)
flag-coordinate = Σ-cong-equiv C.axes-at-origin (λ _ → O.diagonals-at-origin)
flag-action : R.Rotation → (A.Axis × O.Diagonal) → (A.Axis × O.Diagonal)
flag-action r (a , d) = R.act-axis r a , O.diagonal-act r d
flag-monodromy : (r : R.Rotation) (m : Both C.origin)
  → flag-coordinate .fst (subst Both (C.T.turn r) m) ≡ flag-action r (flag-coordinate .fst m)
flag-monodromy r (a , d) = cong₂ _,_ (C.axis-monodromy r a)
  (C.T.turn-on-coordinates O.diagonal-act r d)
module Flag = Coordinates Both flag-coordinate flag-action flag-monodromy using (at-coordinate)

private
  flag-stabilizer : (Σ[ r ∈ R.Rotation ]
    flag-action r (A.z-axis , O.main-diagonal) ≡ (A.z-axis , O.main-diagonal)) ≃ Finite.FlagStabilizer
  flag-stabilizer = Σ-cong-equiv-snd λ r → propBiimpl→Equiv
    (isSet× FC.isSetFin (isSet× isSetBool isSetBool) _ _)
    (isProp× (FC.isSetFin _ _) (isSet× isSetBool isSetBool _ _))
    (λ p → cong fst p , cong snd p) (λ { (p , q) → cong₂ _,_ p q })

flag-origin-two : Path FlagBase Connected.flag-origin Connected.flag-origin ≃ SF.Fin 2
flag-origin-two = compEquiv (Flag.at-coordinate (A.z-axis , O.main-diagonal))
  (compEquiv flag-stabilizer Finite.flag-two)

flag-two : (m : FlagBase) → PT.∥ (m ≡ m) ≃ SF.Fin 2 ∥₁
flag-two m = Tr.rec PT.squash₁
  (λ p → subst (λ m → PT.∥ (m ≡ m) ≃ SF.Fin 2 ∥₁) p PT.∣ flag-origin-two ∣₁)
  (isConnectedPath 1 Connected.flag-base-connected Connected.flag-origin m .fst)

module WithLocalTwo
  (local-two : (U : C.Base) (t : F.FramesAt U)
    → PT.∥ πGr 0 (F.FramesAt U , t) .fst ≃ Cubical.Data.Bool.Bool ∥₁) where

  pole-order : (s : Oriented.Oriented) → PT.∥ πGr 0 (Oriented.Oriented , s) .fst ≃ SF.Fin 8 ∥₁
  pole-order ((U , t) , v) = Count.Marked.count-two F.FramesAt C.Vertices U t v
    (F.frames-at-connected U) (pole-four (U , v)) (local-two U t)

  flag-order : (s : F.Marks.Flags) → PT.∥ πGr 0 (F.Marks.Flags , s) .fst ≃ SF.Fin 4 ∥₁
  flag-order ((U , t) , a , d) = Count.Marked.count-two F.FramesAt Both U t (a , d)
    (F.frames-at-connected U) (flag-two (U , a , d)) (local-two U t)
