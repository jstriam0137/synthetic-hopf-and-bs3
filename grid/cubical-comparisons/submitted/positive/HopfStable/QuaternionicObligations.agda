{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.QuaternionicObligations where

-- A conditional completion theorem for the ACTUAL uniform quaternionic
-- Hopf class. The remaining topological hypotheses are explicit fields;
-- this file does not construct an inhabitant of Order24Inputs.
-- The weak multiplication/translation interface alone does not imply 24.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import HopfStable.QuaternionicOrder
open import HopfStable.OrderTransport
open import HopfStable.IntegerModTwo using (integer-hom-determined-by-one)
open import HopfStable.WhiteheadSuspension using
  (quaternionic-whitehead-square; quaternionic-whitehead-square-suspends-to-zero)
import HopfStable.Quaternionic as Quaternionic

private
  variable ℓ : Level

-- false keeps w; true reverses its orientation. This controls the sign
-- of the free coefficient without silently imposing an orientation.
orient : (G : Group ℓ) → Bool → fst G → fst G
orient G false w = w
orient G true w = GroupStr.inv (snd G) w

private
  oriented-kernel : (G H : Group ℓ) (f : GroupHom G H)
    (w : fst G) → isInKer f w → (orientation : Bool)
    → isInKer f (orient G orientation w)
  oriented-kernel G H f w kernel false = kernel
  oriented-kernel G H f w kernel true =
    IsGroupHom.presinv (snd f) w
    ∙ cong (GroupStr.inv (snd H)) kernel
    ∙ GroupTheory.inv1g H

  correction-image : (G H : Group ℓ) (f : GroupHom G H)
    (x w : fst G) → isInKer f w
    → fst f (GroupStr._·_ (snd G) (GroupStr._·_ (snd G) x x)
                (GroupStr.inv (snd G) w))
      ≡ GroupStr._·_ (snd H) (fst f x) (fst f x)
  correction-image G H f x w kernel =
    IsGroupHom.pres· (snd f) (GroupStr._·_ (snd G) x x) (GroupStr.inv (snd G) w)
    ∙ cong₂ (GroupStr._·_ (snd H))
        (IsGroupHom.pres· (snd f) x x)
        (IsGroupHom.presinv (snd f) w
         ∙ cong (GroupStr.inv (snd H)) kernel
         ∙ GroupTheory.inv1g H)
    ∙ GroupStr.·IdR (snd H) (GroupStr._·_ (snd H) (fst f x) (fst f x))

module Construction (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  module Q = Quaternionic.Construction e raw leftAtUnit rightAtUnit

  G7 : Group₀
  G7 = π'Gr 6 (S₊∙ 4)
  G8 : Group₀
  G8 = π'Gr 7 (S₊∙ 5)

  suspension : GroupHom G7 G8
  suspension = suspMapπ'Hom 6

  oriented-whitehead : Bool → fst G7
  oriented-whitehead orientation = orient G7 orientation quaternionic-whitehead-square

  oriented-whitehead-in-kernel : (orientation : Bool)
    → isInKer suspension (oriented-whitehead orientation)
  oriented-whitehead-in-kernel =
    oriented-kernel G7 G8 suspension quaternionic-whitehead-square
      quaternionic-whitehead-square-suspends-to-zero

  correction : Bool → fst G7
  correction orientation =
    GroupStr._·_ (snd G7) (GroupStr._·_ (snd G7) Q.hopf-class Q.hopf-class)
      (GroupStr.inv (snd G7) (oriented-whitehead orientation))

  correction-suspends-to-double : (orientation : Bool)
    → fst suspension (correction orientation)
      ≡ GroupStr._·_ (snd G8) Q.suspended-hopf-class Q.suspended-hopf-class
  correction-suspends-to-double orientation =
    correction-image G7 G8 suspension Q.hopf-class (oriented-whitehead orientation)
      (oriented-whitehead-in-kernel orientation)

  -- These are the precise outstanding geometric obligations. Reflection
  -- is required only on the twelve candidate powers of this correction,
  -- not on the whole suspension homomorphism.
  record Order24Inputs : Type₀ where
    field
      orientation : Bool
      correction-order12 : HasExactOrder G7 12 (correction orientation)
      suspension-reflects-correction-zero : (k : Fin 12)
        → isInKer suspension (pow G7 (fst k) (correction orientation))
        → pow G7 (fst k) (correction orientation) ≡ GroupStr.1g (snd G7)

  module Completion (inputs : Order24Inputs) where
    open Order24Inputs inputs

    suspended-correction-order12 :
      HasExactOrder G8 12 (fst suspension (correction orientation))
    suspended-correction-order12 =
      image-order-from-cycle-reflection G7 G8 suspension 12 (correction orientation)
        correction-order12 suspension-reflects-correction-zero

    suspended-hopf-order24 : HasExactOrder G8 24 Q.suspended-hopf-class
    suspended-hopf-order24 =
      relationOrder12→order24 G8 Q.suspended-hopf-class
        (fst suspension (correction orientation))
        (sym (correction-suspends-to-double orientation))
        suspended-correction-order12

  -- An independent normalization target already has a library evaluator.
  -- A value +1 would split the degree-to-Hopf map, but does not determine
  -- the correction's torsion or its order after suspension.
  hopf-invariant : GroupHom G7 ℤGroup
  hopf-invariant = GroupHom-HopfInvariant-π' 2

  normalized-degree-retraction : fst hopf-invariant Q.hopf-class ≡ pos 1
    → (z : ℤ) → fst hopf-invariant (fst Q.degree-to-hopf z) ≡ z
  normalized-degree-retraction normalization =
    integer-hom-determined-by-one
      (compGroupHom Q.degree-to-hopf hopf-invariant) idGroupHom
      (cong (fst hopf-invariant) Q.degree-one-is-hopf ∙ normalization)
