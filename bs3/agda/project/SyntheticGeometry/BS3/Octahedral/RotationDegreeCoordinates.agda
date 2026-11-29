{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates where

-- Coordinate comparison for positive chambers of the actual moving
-- signed flag sphere.  Positivity is read from the actual rotation
-- action and is compared with the checked numeric chamber parity.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; _and_)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.BooleanReflection as BR
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (both-true)
open import SyntheticGeometry.BS3.Octahedral.SignedRelabelling

Presentation : C.Base → P.Presentation ℓ-zero
Presentation T = F.Signed.presentation (C.Axes T) (C.Signs T)

Triangles : C.Base → Type₀
Triangles T = P.Presentation.Triangle (Presentation T)

enum-axes : S.Axis ≃ C.Axes C.origin
enum-axes = compEquiv (invEquiv C.axis-flags-equiv) (invEquiv C.axes-at-origin)

private
  signed-path = signed-relabel-path enum-axes (λ _ → Bool) (C.Signs C.origin)
    (λ i → invEquiv (C.signs-at-origin i))

standard-path : N.presentation ≡ F.Standard.presentation
standard-path = N.numeric-presentation-path ∙ F.coordinate-presentation-path

number-path : N.presentation ≡ Presentation C.origin
number-path = standard-path ∙ signed-path .fst

label : N.Triangle → F.Standard.Triangles
label t = F.label-triangle (N.triangle-to-label t)

lift-flag : N.Triangle → Triangles C.origin
lift-flag t = relabel-triangle enum-axes (λ i → invEquiv (C.signs-at-origin i)) (label t)

lift-flag-beta : (t : N.Triangle) → subst P.Presentation.Triangle number-path t ≡ lift-flag t
lift-flag-beta t = substComposite P.Presentation.Triangle standard-path (signed-path .fst) t
  ∙ cong (subst P.Presentation.Triangle (signed-path .fst))
    (substComposite P.Presentation.Triangle N.numeric-presentation-path F.coordinate-presentation-path t
      ∙ cong (subst P.Presentation.Triangle F.coordinate-presentation-path) (N.numeric-chamber-beta t)
      ∙ F.coordinate-chamber-beta (N.triangle-to-label t))
  ∙ signed-path .snd (label t)

frame-equiv : N.Triangle ≃ Triangles C.origin
frame-equiv = pathToEquiv (cong P.Presentation.Triangle number-path)

sphere-equiv : N.NumericCone ≃ C.FlagFamily C.origin
sphere-equiv = pathToEquiv (cong P.Realization number-path)

corner-at : (T : C.Base) → C.T.carrier T → Triangles T → C.Axes T → A.Vertex
corner-at T t c i = c .fst .fst i .fst .fst t

determinant : (T : C.Base) → C.T.carrier T → Triangles T → C.Axes T → Bool
determinant T t c k = R.positive-frame
  (corner-at T t c (c .snd .fst)) (corner-at T t c (c .fst .snd)) (corner-at T t c k)

Oriented : (T : C.Base) → Triangles T → Type₀
Oriented T c = Σ[ k ∈ C.Axes T ] ((t : C.T.carrier T) → determinant T t c k ≡ true)

verts-at-id : (i : C.Axes C.origin) (l : C.Signs C.origin i)
  → l .fst .fst R.identity ≡ (C.axes-at-origin .fst i , C.signs-at-origin i .fst l)
verts-at-id i l k = cong (λ a → a .fst R.identity) (l .snd) k
  , sym (transportRefl (l .fst .fst R.identity .snd)) k

sign-at : (t : R.Rotation) (v : C.Vertices C.origin)
  → v .fst t ≡ R.act t (v .fst R.identity)
sign-at t v = cong (v .fst) (sym (R.right-identity t)) ∙ v .snd t R.identity

determinant-at : (t : R.Rotation) (c : Triangles C.origin) (k : C.Axes C.origin)
  → determinant C.origin t c k ≡ determinant C.origin R.identity c k
determinant-at t c k = cong₃ R.positive-frame
  (sign-at t (c .fst .fst (c .snd .fst) .fst))
  (sign-at t (c .fst .fst (c .fst .snd) .fst))
  (sign-at t (c .fst .fst k .fst))
  ∙ R.preserves-orientation t _ _ _

bare-corner : N.Triangle → S.Axis → A.Vertex
bare-corner c i = C.flags-to-axis i , label c .fst .fst i

corner-beta : (c : N.Triangle) (i : S.Axis)
  → corner-at C.origin R.identity (lift-flag c) (enum-axes .fst i) ≡ bare-corner c i
corner-beta c i = verts-at-id (enum-axes .fst i) (lift-flag c .fst .fst (enum-axes .fst i))
  ∙ cong₂ _,_ (secEq C.axes-at-origin (C.flags-to-axis i))
    (secEq (C.signs-at-origin (enum-axes .fst i)) (label c .fst .fst (invEq enum-axes (enum-axes .fst i)))
      ∙ cong (label c .fst .fst) (retEq enum-axes i))

bare-det : N.Triangle → S.Axis → Bool
bare-det c k = R.positive-frame (bare-corner c (label c .snd .fst))
  (bare-corner c (label c .fst .snd)) (bare-corner c k)

det-beta : (c : N.Triangle) (k : S.Axis)
  → determinant C.origin R.identity (lift-flag c) (enum-axes .fst k) ≡ bare-det c k
det-beta c k = cong₃ R.positive-frame (corner-beta c (label c .snd .fst))
  (corner-beta c (label c .fst .snd)) (corner-beta c k)

private
  axis-exhaustion : BR.Exhaustion S.Axis
  BR.Exhaustion.all axis-exhaustion p = p S.x₀ and (p S.x₁ and p S.x₂)
  BR.Exhaustion.sound axis-exhaustion p h S.x₀ = both-true _ _ h .fst
  BR.Exhaustion.sound axis-exhaustion p h S.x₁ = both-true _ _ (both-true _ _ h .snd) .fst
  BR.Exhaustion.sound axis-exhaustion p h S.x₂ = both-true _ _ (both-true _ _ h .snd) .snd

det-parity : (c : N.Triangle) (k : S.Axis) → bare-det c k ≡ true → D.positive c ≡ true
det-parity c k = BR.implies-sound (bare-det c k) (D.positive c)
  (BR.Exhaustion.sound (BR.product-exhaustion D.triangle-exhaustion axis-exhaustion)
    (λ { (c , k) → BR.implies (bare-det c k) (D.positive c) }) refl (c , k))

root-det : bare-det N.T-t00001 S.x₂ ≡ true
root-det = refl
