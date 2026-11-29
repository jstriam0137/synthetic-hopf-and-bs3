{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.ChamberSigns where

-- The sign is intrinsic to the actual moving chamber.  Its numeric
-- comparison fixes the same orientation convention as ChamberDual.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true)
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as Turns
import SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite as Finite
import SyntheticGeometry.BS3.Octahedral.BooleanReflection as BR
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates

remaining : (T : C.Base) → Triangles T → C.Axes T
remaining T c = Turns.remaining-axis T (c .fst .snd) (c .snd .fst)

module At (T : C.Base) (c : Triangles T) = Turns.Marked.Frame T
  (c .fst .fst (c .snd .fst) .fst) (c .fst .fst (c .fst .snd) .fst)
  (c .fst .fst (remaining T c) .fst)

positive : (T : C.Base) → Triangles T → Bool
positive T c = At.orientation T c

positive-at : (T : C.Base) (t : C.T.carrier T) (c : Triangles T)
  → determinant T t c (remaining T c) ≡ positive T c
positive-at T t c = At.orientation-at T c t

third-axis : S.Axis → S.Axis → S.Axis
third-axis m j = C.axis-to-flags (Finite.third (C.flags-to-axis m) (C.flags-to-axis j))

remaining-beta : (m j : S.Axis)
  → Turns.remaining-axis C.origin (enum-axes .fst m) (enum-axes .fst j)
    ≡ enum-axes .fst (third-axis m j)
remaining-beta m j = invEq (congEquiv C.axes-at-origin)
  (cong₂ Finite.third (secEq C.axes-at-origin (C.flags-to-axis m))
    (secEq C.axes-at-origin (C.flags-to-axis j))
    ∙ sym (C.axis-flags-retraction (Finite.third (C.flags-to-axis m) (C.flags-to-axis j)))
    ∙ sym (secEq C.axes-at-origin (C.flags-to-axis (third-axis m j))))

bare-positive : N.Triangle → Bool
bare-positive c = bare-det c (third-axis (label c .fst .snd) (label c .snd .fst))

abstract
  numeric-positive : (c : N.Triangle) → bare-positive c ≡ D.positive c
  numeric-positive = BR.check-equality D.triangle-exhaustion BR.bool-eqb BR.bool-eqb-sound
    bare-positive D.positive refl

lift-positive : (c : N.Triangle) → positive C.origin (lift-flag c) ≡ D.positive c
lift-positive c = sym (positive-at C.origin R.identity (lift-flag c))
  ∙ cong (determinant C.origin R.identity (lift-flag c))
    (remaining-beta (label c .fst .snd) (label c .snd .fst))
  ∙ det-beta c (third-axis (label c .fst .snd) (label c .snd .fst))
  ∙ numeric-positive c

numeric-beta : (c : N.Triangle) → positive C.origin (frame-equiv .fst c) ≡ D.positive c
numeric-beta c = cong (positive C.origin) (lift-flag-beta c) ∙ lift-positive c
