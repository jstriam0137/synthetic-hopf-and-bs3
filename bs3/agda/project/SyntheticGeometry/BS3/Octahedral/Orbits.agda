{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Orbits where

-- The actual four body diagonals and twelve axis/diagonal marks.
-- The overlap is the original homotopy pushout of the two forgetful maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; _and_; _or_; isSetBool)
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Fin as Ordinal
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration using (fiberEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as Pushout
import Cubical.HITs.Join as Join
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as BO
import SyntheticGeometry.BS3.Octahedral.Subgroups as Subgroups
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates

Diagonal : Type₀
Diagonal = Bool × Bool

main-diagonal : Diagonal
main-diagonal = true , true

positive : Diagonal → Axis → Bool
positive d i with toℕ i
... | 0 = true
... | 1 = fst d
... | _ = snd d

image-sign : Rotation → Diagonal → Axis → Bool
image-sign r d i with act (inverse r) (i , true)
... | j , s = bool-eqb s (positive d j)

diagonal-act : Rotation → Diagonal → Diagonal
diagonal-act r d =
  bool-eqb (image-sign r d x-axis) (image-sign r d y-axis) ,
  bool-eqb (image-sign r d x-axis) (image-sign r d z-axis)

diagonal-eqb : Diagonal → Diagonal → Bool
diagonal-eqb (x , y) (u , v) = bool-eqb x u and bool-eqb y v

diagonal-eqb-sound : (d e : Diagonal) → diagonal-eqb d e ≡ true → d ≡ e
diagonal-eqb-sound (x , y) (u , v) h i =
  bool-eqb-sound x u (fst parts) i , bool-eqb-sound y v (snd parts) i
  where parts = both-true (bool-eqb x u) (bool-eqb y v) h

diagonal-exhaustion : Exhaustion Diagonal
diagonal-exhaustion = product-exhaustion bool-exhaustion bool-exhaustion

diagonal-unit : (d : Diagonal) → diagonal-act identity d ≡ d
diagonal-unit (true , true) = refl
diagonal-unit (true , false) = refl
diagonal-unit (false , true) = refl
diagonal-unit (false , false) = refl

abstract
  diagonal-product : (r s : Rotation) (d : Diagonal)
    → diagonal-act (compose r s) d ≡ diagonal-act r (diagonal-act s d)
  diagonal-product r s d = check-equality
    (product-exhaustion rotation-exhaustion
      (product-exhaustion rotation-exhaustion diagonal-exhaustion))
    diagonal-eqb diagonal-eqb-sound
    (λ { (r , s , d) → diagonal-act (compose r s) d })
    (λ { (r , s , d) → diagonal-act r (diagonal-act s d) }) refl (r , s , d)

  diagonal-stabilizer : (g : BO.Form) → Subgroups.dic3-member g
    ≡ diagonal-eqb (diagonal-act (quotient g) main-diagonal) main-diagonal
  diagonal-stabilizer = check-equality form-exhaustion bool-eqb bool-eqb-sound
    Subgroups.dic3-member
    (λ g → diagonal-eqb (diagonal-act (quotient g) main-diagonal) main-diagonal) refl

  axis-stabilizer : (g : BO.Form) → Subgroups.q16-member g
    ≡ eq-fin 3 (act-axis (quotient g) z-axis) z-axis
  axis-stabilizer = check-equality form-exhaustion bool-eqb bool-eqb-sound
    Subgroups.q16-member (λ g → eq-fin 3 (act-axis (quotient g) z-axis) z-axis) refl

transporter : Axis → Diagonal → Rotation
transporter i (s , t) with toℕ i | s | t
... | 0 | true | true = quotient (BO.elt 1 0 0)
... | 0 | true | false = quotient (BO.elt 1 0 2)
... | 0 | false | true = quotient (BO.elt 1 1 3)
... | 0 | false | false = quotient (BO.elt 1 1 1)
... | 1 | true | true = quotient (BO.elt 1 1 0)
... | 1 | true | false = quotient (BO.elt 1 1 2)
... | 1 | false | true = quotient (BO.elt 1 0 3)
... | 1 | false | false = quotient (BO.elt 1 0 1)
... | _ | true | true = quotient (BO.elt 0 0 0)
... | _ | true | false = quotient (BO.elt 0 0 2)
... | _ | false | true = quotient (BO.elt 0 0 3)
... | _ | false | false = quotient (BO.elt 0 0 1)

mark-eqb : Axis × Diagonal → Axis × Diagonal → Bool
mark-eqb (i , d) (j , e) = eq-fin 3 i j and diagonal-eqb d e

mark-eqb-sound : (x y : Axis × Diagonal) → mark-eqb x y ≡ true → x ≡ y
mark-eqb-sound (i , d) (j , e) h k =
  eq-fin-sound 3 i j (fst parts) k , diagonal-eqb-sound d e (snd parts) k
  where parts = both-true (eq-fin 3 i j) (diagonal-eqb d e) h

abstract
  transporter-spec : (i : Axis) (d : Diagonal)
    → (act-axis (transporter i d) z-axis , diagonal-act (transporter i d) main-diagonal) ≡ (i , d)
  transporter-spec i d = check-equality
    (product-exhaustion (fin-exhaustion 3) diagonal-exhaustion) mark-eqb mark-eqb-sound
    (λ { (i , d) → act-axis (transporter i d) z-axis , diagonal-act (transporter i d) main-diagonal })
    (idfun (Axis × Diagonal)) refl (i , d)

  flag-stabilizer : (r : Rotation)
    → (eq-fin 3 (act-axis r z-axis) z-axis and diagonal-eqb (diagonal-act r main-diagonal) main-diagonal)
      ≡ (rotation-eqb r identity or rotation-eqb r (quotient BO.u))
  flag-stabilizer = check-equality rotation-exhaustion bool-eqb bool-eqb-sound
    (λ r → eq-fin 3 (act-axis r z-axis) z-axis and diagonal-eqb (diagonal-act r main-diagonal) main-diagonal)
    (λ r → rotation-eqb r identity or rotation-eqb r (quotient BO.u)) refl

Diagonals : Base → Type₀
Diagonals = T.Coordinates diagonal-act

private
  module ED = T.CoordinatesEquivalence (isSet× isSetBool isSetBool)
    diagonal-act diagonal-unit diagonal-product

diagonals-at-origin : Diagonals origin ≃ Diagonal
diagonals-at-origin = ED.coordinate-equiv

diagonals-locally : (U : Base) → PT.∥ Diagonals U ≃ Diagonal ∥₁
diagonals-locally U = PT.rec PT.squash₁
  (λ p → subst (λ U → PT.∥ Diagonals U ≃ Diagonal ∥₁) p (PT.∣ diagonals-at-origin ∣₁))
  (T.path-from-origin U)

axes-set : (U : Base) → isSet (Axes U)
axes-set U = PT.rec isPropIsSet
  (λ e → isOfHLevelRespectEquiv 2 (invEquiv e) (isSetFin {m = 3})) (axes-locally U)

diagonals-set : (U : Base) → isSet (Diagonals U)
diagonals-set U = PT.rec isPropIsSet
  (λ e → isOfHLevelRespectEquiv 2 (invEquiv e) (isSet× isSetBool isSetBool)) (diagonals-locally U)

diagonal-order : Diagonal ≃ Ordinal.Fin 4
diagonal-order = compEquiv
  (Σ-cong-equiv (isoToEquiv Ordinal.Iso-Bool-Fin2)
    (λ _ → isoToEquiv Ordinal.Iso-Bool-Fin2))
  (Ordinal.factorEquiv {n = 2} {m = 2})

mark-order : (Axis × Diagonal) ≃ Ordinal.Fin 12
mark-order = compEquiv
  (Σ-cong-equiv (ordinal-equiv 3) (λ _ → diagonal-order))
  (Ordinal.factorEquiv {n = 3} {m = 4})

module Marks {ℓ : Level} (Y : Base → Type ℓ) where
  Frames : Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  Frames = Σ Base Y

  Axial : Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  Axial = Σ[ w ∈ Frames ] Axes (fst w)

  DiagonalFrames : Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  DiagonalFrames = Σ[ w ∈ Frames ] Diagonals (fst w)

  Flags : Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  Flags = Σ[ w ∈ Frames ] (Axes (fst w) × Diagonals (fst w))

  flag-axis : Flags → Axial
  flag-axis (w , a , d) = w , a

  flag-diagonal : Flags → DiagonalFrames
  flag-diagonal (w , a , d) = w , d

  OrbitOverlap : Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  OrbitOverlap = Pushout.Pushout flag-axis flag-diagonal

  forget-marks : OrbitOverlap → Frames
  forget-marks (Pushout.inl (w , a)) = w
  forget-marks (Pushout.inr (w , d)) = w
  forget-marks (Pushout.push (w , a , d) i) = w

  axis-cover : isOfHLevelFun 2 (fst {B = λ (w : Frames) → Axes (fst w)})
  axis-cover w = isOfHLevelRespectEquiv 2
    (invEquiv (fiberEquiv (λ (w : Frames) → Axes (fst w)) w)) (axes-set (fst w))

  diagonal-cover : isOfHLevelFun 2 (fst {B = λ (w : Frames) → Diagonals (fst w)})
  diagonal-cover w = isOfHLevelRespectEquiv 2
    (invEquiv (fiberEquiv (λ (w : Frames) → Diagonals (fst w)) w)) (diagonals-set (fst w))

  private
    axis-nesting : Iso Flags (Σ[ z ∈ Axial ] Diagonals (fst (fst z)))
    axis-nesting .Iso.fun (w , a , d) = (w , a) , d
    axis-nesting .Iso.inv ((w , a) , d) = w , a , d
    axis-nesting .Iso.sec z = refl
    axis-nesting .Iso.ret z = refl

    diagonal-nesting : Iso Flags (Σ[ z ∈ DiagonalFrames ] Axes (fst (fst z)))
    diagonal-nesting .Iso.fun (w , a , d) = (w , d) , a
    diagonal-nesting .Iso.inv ((w , d) , a) = w , a , d
    diagonal-nesting .Iso.sec z = refl
    diagonal-nesting .Iso.ret z = refl

  flags-over-axis : (z : Axial) → fiber flag-axis z ≃ Diagonals (fst (fst z))
  flags-over-axis z = compEquiv (Σ-cong-equiv-fst (isoToEquiv axis-nesting))
    (fiberEquiv (λ (z : Axial) → Diagonals (fst (fst z))) z)

  flags-over-diagonal : (z : DiagonalFrames) → fiber flag-diagonal z ≃ Axes (fst (fst z))
  flags-over-diagonal z = compEquiv (Σ-cong-equiv-fst (isoToEquiv diagonal-nesting))
    (fiberEquiv (λ (z : DiagonalFrames) → Axes (fst (fst z))) z)

  flag-axis-cover : isOfHLevelFun 2 flag-axis
  flag-axis-cover z = isOfHLevelRespectEquiv 2 (invEquiv (flags-over-axis z))
    (diagonals-set (fst (fst z)))

  flag-diagonal-cover : isOfHLevelFun 2 flag-diagonal
  flag-diagonal-cover z = isOfHLevelRespectEquiv 2 (invEquiv (flags-over-diagonal z))
    (axes-set (fst (fst z)))

  axis-degree : (w : Frames)
    → PT.∥ fiber (fst {B = λ (w : Frames) → Axes (fst w)}) w ≃ Ordinal.Fin 3 ∥₁
  axis-degree w = PT.map
    (λ e → compEquiv (fiberEquiv (λ (w : Frames) → Axes (fst w)) w)
      (compEquiv e (ordinal-equiv 3))) (axes-locally (fst w))

  diagonal-degree : (w : Frames)
    → PT.∥ fiber (fst {B = λ (w : Frames) → Diagonals (fst w)}) w ≃ Ordinal.Fin 4 ∥₁
  diagonal-degree w = PT.map
    (λ e → compEquiv (fiberEquiv (λ (w : Frames) → Diagonals (fst w)) w)
      (compEquiv e diagonal-order)) (diagonals-locally (fst w))

  flag-degree : (w : Frames)
    → PT.∥ fiber (fst {B = λ (w : Frames) → Axes (fst w) × Diagonals (fst w)}) w
      ≃ Ordinal.Fin 12 ∥₁
  flag-degree w = PT.map2
    (λ e f → compEquiv (fiberEquiv (λ (w : Frames) → Axes (fst w) × Diagonals (fst w)) w)
      (compEquiv (Σ-cong-equiv e (λ _ → f)) mark-order))
    (axes-locally (fst w)) (diagonals-locally (fst w))

  flag-axis-degree : (z : Axial) → PT.∥ fiber flag-axis z ≃ Ordinal.Fin 4 ∥₁
  flag-axis-degree z = PT.map (λ e → compEquiv (flags-over-axis z) (compEquiv e diagonal-order))
    (diagonals-locally (fst (fst z)))

  flag-diagonal-degree : (z : DiagonalFrames) → PT.∥ fiber flag-diagonal z ≃ Ordinal.Fin 3 ∥₁
  flag-diagonal-degree z = PT.map (λ e → compEquiv (flags-over-diagonal z) (compEquiv e (ordinal-equiv 3)))
    (axes-locally (fst (fst z)))

  IncidenceGraph : Frames → Type₀
  IncidenceGraph w = Join.join (Axes (fst w)) (Diagonals (fst w))

  overlap-to-coordinates : OrbitOverlap → Σ Frames IncidenceGraph
  overlap-to-coordinates (Pushout.inl (w , a)) = w , Join.inl a
  overlap-to-coordinates (Pushout.inr (w , d)) = w , Join.inr d
  overlap-to-coordinates (Pushout.push (w , a , d) i) = w , Join.push a d i

  coordinates-to-overlap : Σ Frames IncidenceGraph → OrbitOverlap
  coordinates-to-overlap (w , Join.inl a) = Pushout.inl (w , a)
  coordinates-to-overlap (w , Join.inr d) = Pushout.inr (w , d)
  coordinates-to-overlap (w , Join.push a d i) = Pushout.push (w , a , d) i

  coordinates-overlap-section : (z : Σ Frames IncidenceGraph)
    → overlap-to-coordinates (coordinates-to-overlap z) ≡ z
  coordinates-overlap-section (w , Join.inl a) = refl
  coordinates-overlap-section (w , Join.inr d) = refl
  coordinates-overlap-section (w , Join.push a d i) = refl

  coordinates-overlap-retraction : (z : OrbitOverlap)
    → coordinates-to-overlap (overlap-to-coordinates z) ≡ z
  coordinates-overlap-retraction (Pushout.inl (w , a)) = refl
  coordinates-overlap-retraction (Pushout.inr (w , d)) = refl
  coordinates-overlap-retraction (Pushout.push (w , a , d) i) = refl

  overlap-coordinate-equiv : OrbitOverlap ≃ Σ Frames IncidenceGraph
  overlap-coordinate-equiv = isoToEquiv
    (iso overlap-to-coordinates coordinates-to-overlap
      coordinates-overlap-section coordinates-overlap-retraction)

  overlap-projection : (z : OrbitOverlap) → fst (overlap-to-coordinates z) ≡ forget-marks z
  overlap-projection (Pushout.inl (w , a)) = refl
  overlap-projection (Pushout.inr (w , d)) = refl
  overlap-projection (Pushout.push (w , a , d) i) = refl

  incidence-fiber : (w : Frames) → fiber forget-marks w ≃ IncidenceGraph w
  incidence-fiber w = compEquiv
    (Σ-cong-equiv-snd (λ z → compPathlEquiv (overlap-projection z)))
    (compEquiv (Σ-cong-equiv-fst overlap-coordinate-equiv) (fiberEquiv IncidenceGraph w))
