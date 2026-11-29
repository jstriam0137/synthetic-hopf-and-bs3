{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.LowerGeometry.FrameSubgroups where

-- Three subgroup coordinates are derived from one coordinate on the
-- actual unmarked frame space.  The input comparison is its literal
-- projection to the rotation torsor; no separate marking readers occur.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; _and_; isSetBool)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SyntheticGeometry.BS3.TorsorFundamentalGroup
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.LowerGeometry.CoverStabilizer as Cover

abstract
  axis-table : (g : B.Form) → S.q16-member g
    ≡ eq-fin 3 (R.act-axis (R.inverse (R.quotient g)) A.z-axis) A.z-axis
  axis-table = check-equality S.form-exhaustion bool-eqb bool-eqb-sound
    S.q16-member (λ g → eq-fin 3 (R.act-axis (R.inverse (R.quotient g)) A.z-axis) A.z-axis) refl

  diagonal-table : (g : B.Form) → S.dic3-member g
    ≡ O.diagonal-eqb (O.diagonal-act (R.inverse (R.quotient g)) O.main-diagonal) O.main-diagonal
  diagonal-table = check-equality S.form-exhaustion bool-eqb bool-eqb-sound
    S.dic3-member
    (λ g → O.diagonal-eqb (O.diagonal-act (R.inverse (R.quotient g)) O.main-diagonal) O.main-diagonal) refl

module Family {ℓ : Level} (Y : C.Base → Type ℓ) (t : Y C.origin) where
  module Marks = O.Marks Y
  module Read = Reader R.rotation-group

  w : Marks.Frames
  w = C.origin , t

  axis : C.Axes C.origin
  axis = invEq C.axes-at-origin A.z-axis

  diagonal : O.Diagonals C.origin
  diagonal = invEq O.diagonals-at-origin O.main-diagonal

  flag : Marks.Flags
  flag = w , axis , diagonal

  module Ax = Cover.Cover (λ (w : Marks.Frames) → C.Axes (w .fst))
    (λ w → O.axes-set (w .fst)) w axis
  module Di = Cover.Cover (λ (w : Marks.Frames) → O.Diagonals (w .fst))
    (λ w → O.diagonals-set (w .fst)) w diagonal
  module Fl = Cover.Cover (λ (w : Marks.Frames) → C.Axes (w .fst) × O.Diagonals (w .fst))
    (λ w → isSet× (O.axes-set (w .fst)) (O.diagonals-set (w .fst))) w (axis , diagonal)

  rotation : GroupHom (πGr 0 (Marks.Frames , w)) R.rotation-group
  rotation = compGroupHom (group-action-on-paths fst w) Read.torsor-pi-read

  axis-monodromy : (p : πGr 0 (Marks.Frames , w) .fst)
    → C.axes-at-origin .fst (Ax.monodromy p)
      ≡ R.act-axis (R.inverse (rotation .fst p)) A.z-axis
  axis-monodromy = ST.elim (λ _ → isProp→isSet (isSetFin _ _))
    (λ p → Read.loop-coordinate R.act-axis axis (cong fst p)
      ∙ cong (R.act-axis (R.inverse (rotation .fst ST.∣ p ∣₂))) (secEq C.axes-at-origin A.z-axis))

  diagonal-monodromy : (p : πGr 0 (Marks.Frames , w) .fst)
    → O.diagonals-at-origin .fst (Di.monodromy p)
      ≡ O.diagonal-act (R.inverse (rotation .fst p)) O.main-diagonal
  diagonal-monodromy = ST.elim (λ _ → isProp→isSet (isSet× isSetBool isSetBool _ _))
    (λ p → Read.loop-coordinate O.diagonal-act diagonal (cong fst p)
      ∙ cong (O.diagonal-act (R.inverse (rotation .fst ST.∣ p ∣₂)))
        (secEq O.diagonals-at-origin O.main-diagonal))

  pair-monodromy : (p : πGr 0 (Marks.Frames , w) .fst)
    → Fl.monodromy p ≡ (Ax.monodromy p , Di.monodromy p)
  pair-monodromy = ST.elim
    (λ _ → isProp→isSet (isSet× (O.axes-set C.origin) (O.diagonals-set C.origin) _ _))
    (λ p → refl)

  module Recognized
    (frame-iso : GroupIso B.binary-octahedral-group (πGr 0 (Marks.Frames , w)))
    (over : (g : B.Form) → rotation .fst (Iso.fun (frame-iso .fst) g) ≡ R.quotient g) where

    private
      read = Iso.fun (frame-iso .fst)

      axis-fixed : (g : B.Form) → Ax.monodromy (read g) ≡ axis
        → R.act-axis (R.inverse (R.quotient g)) A.z-axis ≡ A.z-axis
      axis-fixed g p = sym (cong (λ r → R.act-axis (R.inverse r) A.z-axis) (over g))
        ∙ sym (axis-monodromy (read g)) ∙ cong (C.axes-at-origin .fst) p
        ∙ secEq C.axes-at-origin A.z-axis

      axis-member : (g : B.Form) → Ax.monodromy (read g) ≡ axis → S.q16-member g ≡ true
      axis-member g p = axis-table g ∙ cong (λ a → eq-fin 3 a A.z-axis) (axis-fixed g p)

      axis-lift : (g : B.Form) → S.q16-member g ≡ true → Ax.monodromy (read g) ≡ axis
      axis-lift g p = isoFunInjective (equivToIso C.axes-at-origin) _ _
        (axis-monodromy (read g)
          ∙ cong (λ r → R.act-axis (R.inverse r) A.z-axis) (over g)
          ∙ eq-fin-sound 3 _ _ (sym (axis-table g) ∙ p)
          ∙ sym (secEq C.axes-at-origin A.z-axis))

      diagonal-fixed : (g : B.Form) → Di.monodromy (read g) ≡ diagonal
        → O.diagonal-act (R.inverse (R.quotient g)) O.main-diagonal ≡ O.main-diagonal
      diagonal-fixed g p = sym (cong (λ r → O.diagonal-act (R.inverse r) O.main-diagonal) (over g))
        ∙ sym (diagonal-monodromy (read g)) ∙ cong (O.diagonals-at-origin .fst) p
        ∙ secEq O.diagonals-at-origin O.main-diagonal

      diagonal-member : (g : B.Form) → Di.monodromy (read g) ≡ diagonal → S.dic3-member g ≡ true
      diagonal-member g p = diagonal-table g
        ∙ cong (λ a → O.diagonal-eqb a O.main-diagonal) (diagonal-fixed g p)

      diagonal-lift : (g : B.Form) → S.dic3-member g ≡ true → Di.monodromy (read g) ≡ diagonal
      diagonal-lift g p = isoFunInjective (equivToIso O.diagonals-at-origin) _ _
        (diagonal-monodromy (read g)
          ∙ cong (λ r → O.diagonal-act (R.inverse r) O.main-diagonal) (over g)
          ∙ O.diagonal-eqb-sound _ _ (sym (diagonal-table g) ∙ p)
          ∙ sym (secEq O.diagonals-at-origin O.main-diagonal))

      common-member : (g : B.Form) → Fl.monodromy (read g) ≡ (axis , diagonal)
        → S.common-member g ≡ true
      common-member g p = cong₂ _and_
        (axis-member g (cong fst (sym (pair-monodromy (read g)) ∙ p)))
        (diagonal-member g (cong snd (sym (pair-monodromy (read g)) ∙ p)))

      common-lift : (g : B.Form) → S.common-member g ≡ true
        → Fl.monodromy (read g) ≡ (axis , diagonal)
      common-lift g p = pair-monodromy (read g) ∙ cong₂ _,_
        (axis-lift g (both-true (S.q16-member g) (S.dic3-member g) p .fst))
        (diagonal-lift g (both-true (S.q16-member g) (S.dic3-member g) p .snd))

    module AxisCoordinates = Ax.Coordinates B.binary-octahedral-group frame-iso S.q16 axis-member axis-lift
    module DiagonalCoordinates = Di.Coordinates B.binary-octahedral-group frame-iso S.dic3 diagonal-member diagonal-lift
    module FlagCoordinates = Fl.Coordinates B.binary-octahedral-group frame-iso S.common common-member common-lift

    axis-iso : GroupIso (πGr 0 (Marks.Axial , (w , axis))) S.Q16
    axis-iso = AxisCoordinates.cover-subgroup-iso

    diagonal-iso : GroupIso (πGr 0 (Marks.DiagonalFrames , (w , diagonal))) S.Dic3
    diagonal-iso = DiagonalCoordinates.cover-subgroup-iso

    flag-iso : GroupIso (πGr 0 (Marks.Flags , flag)) S.Common
    flag-iso = FlagCoordinates.cover-subgroup-iso

    axis-projects : (g : πGr 0 (Marks.Axial , (w , axis)) .fst)
      → Iso.fun (axis-iso .fst) g .fst ≡ Iso.inv (frame-iso .fst) (Ax.inclusion .fst g)
    axis-projects g = refl

    diagonal-projects : (g : πGr 0 (Marks.DiagonalFrames , (w , diagonal)) .fst)
      → Iso.fun (diagonal-iso .fst) g .fst ≡ Iso.inv (frame-iso .fst) (Di.inclusion .fst g)
    diagonal-projects g = refl

    axis-square : (g : πGr 0 (Marks.Flags , flag) .fst)
      → Iso.fun (axis-iso .fst) (group-action-on-paths Marks.flag-axis flag .fst g)
        ≡ S.common-q16 .fst (Iso.fun (flag-iso .fst) g)
    axis-square = ST.elim (λ _ → isProp→isSet (GroupStr.is-set (S.Q16 .snd) _ _))
      (λ p → Σ≡Prop (λ g → isSetBool (S.q16-member g) true) refl)

    diagonal-square : (g : πGr 0 (Marks.Flags , flag) .fst)
      → Iso.fun (diagonal-iso .fst) (group-action-on-paths Marks.flag-diagonal flag .fst g)
        ≡ S.common-dic3 .fst (Iso.fun (flag-iso .fst) g)
    diagonal-square = ST.elim (λ _ → isProp→isSet (GroupStr.is-set (S.Dic3 .snd) _ _))
      (λ p → Σ≡Prop (λ g → isSetBool (S.dic3-member g) true) refl)
