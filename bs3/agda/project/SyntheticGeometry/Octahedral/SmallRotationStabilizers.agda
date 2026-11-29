{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Octahedral.SmallRotationStabilizers where

-- Exact stabilizer cardinalities in the literal 24-rotation table.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; _and_; if_then_else_)
import Cubical.Data.SumFin as SF
import SyntheticGeometry.BS3.Octahedral.FiniteCheck as FC
import SyntheticGeometry.BS3.Octahedral.BooleanReflection as BR
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.TriangleRotationLifts as T

pole : A.Vertex
pole = A.z-axis , true

PoleStabilizer : Type₀
PoleStabilizer = Σ[ r ∈ R.Rotation ] R.act r pole ≡ pole

private
  pole-rotation : FC.Fin 4 → R.Rotation
  pole-rotation i = FC.fzero , FC.fzero , i
  pole-fixed : (i : FC.Fin 4) → R.act (pole-rotation i) pole ≡ pole
  pole-fixed = BR.check-equality (BR.fin-exhaustion 4) A.vertex-eqb A.vertex-eqb-sound
    (λ i → R.act (pole-rotation i) pole) (λ _ → pole) refl

  pole-test : R.Rotation → Bool
  pole-test r = BR.implies (A.vertex-eqb (R.act r pole) pole)
    (R.rotation-eqb r (pole-rotation (r .snd .snd)))
  pole-complete : (r : R.Rotation) → R.act r pole ≡ pole → r ≡ pole-rotation (r .snd .snd)
  pole-complete r fixed = R.rotation-eqb-sound _ _
    (BR.implies-sound _ _ (R.rotation-exhaustion .BR.sound pole-test refl r)
      (cong (λ v → A.vertex-eqb v pole) fixed))

  pole-iso : Iso PoleStabilizer (FC.Fin 4)
  pole-iso .Iso.fun x = x .fst .snd .snd
  pole-iso .Iso.inv i = pole-rotation i , pole-fixed i
  pole-iso .Iso.sec _ = refl
  pole-iso .Iso.ret (r , p) = Σ≡Prop (λ _ → isSet× FC.isSetFin isSetBool _ _)
    (sym (pole-complete r p))

pole-four : PoleStabilizer ≃ SF.Fin 4
pole-four = compEquiv (isoToEquiv pole-iso)
  (compEquiv (FC.ordinal-equiv 4) (invEquiv (SF.SumFin≃Fin 4)))

FlagStabilizer : Type₀
FlagStabilizer = Σ[ r ∈ R.Rotation ]
  (R.act-axis r A.z-axis ≡ A.z-axis) × (O.diagonal-act r O.main-diagonal ≡ O.main-diagonal)

private
  flag-rotation : Bool → R.Rotation
  flag-rotation true = R.identity
  flag-rotation false = T.edge
  flag-fixed : (s : Bool)
    → (R.act-axis (flag-rotation s) A.z-axis ≡ A.z-axis)
      × (O.diagonal-act (flag-rotation s) O.main-diagonal ≡ O.main-diagonal)
  flag-fixed true = refl , refl
  flag-fixed false = refl , refl
  flag-index : R.Rotation → Bool
  flag-index r = R.rotation-eqb r R.identity
  flag-test : R.Rotation → Bool
  flag-test r = BR.implies
    (FC.eq-fin 3 (R.act-axis r A.z-axis) A.z-axis
      and O.diagonal-eqb (O.diagonal-act r O.main-diagonal) O.main-diagonal)
    (R.rotation-eqb (flag-rotation (flag-index r)) r)
  flag-complete : (r : R.Rotation)
    → R.act-axis r A.z-axis ≡ A.z-axis
    → O.diagonal-act r O.main-diagonal ≡ O.main-diagonal
    → flag-rotation (flag-index r) ≡ r
  flag-complete r axis diagonal = R.rotation-eqb-sound _ _
    (BR.implies-sound _ _ (R.rotation-exhaustion .BR.sound flag-test refl r)
      (cong₂ _and_ (cong (λ a → FC.eq-fin 3 a A.z-axis) axis)
        (cong (λ d → O.diagonal-eqb d O.main-diagonal) diagonal)))

  flag-iso : Iso FlagStabilizer Bool
  flag-iso .Iso.fun x = flag-index (x .fst)
  flag-iso .Iso.inv s = flag-rotation s , flag-fixed s
  flag-iso .Iso.sec true = refl
  flag-iso .Iso.sec false = refl
  flag-iso .Iso.ret (r , a , d) = Σ≡Prop
    (λ _ → isProp× (FC.isSetFin _ _) (isSet× isSetBool isSetBool _ _)) (flag-complete r a d)

flag-two : FlagStabilizer ≃ SF.Fin 2
flag-two = compEquiv (isoToEquiv flag-iso) (invEquiv SF.SumFin2≃Bool)
