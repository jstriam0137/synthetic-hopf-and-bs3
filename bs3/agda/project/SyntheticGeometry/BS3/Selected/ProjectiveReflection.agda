{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProjectiveReflection where

-- Reflection reverses the two original square semicircles.  The finite
-- seam calculation is descended only into the proposition of 2-paths
-- in the actual circle, then used on both suspension meridians.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Join as Jn
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Sn.Properties as Sn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; two-point-origin)
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
open import SyntheticGeometry.BS3.Polar.Directions using (square-circle)
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Selected.ProjectiveSquare as Square
import SyntheticGeometry.BS3.Selected.ProjectiveCircleAction as Action

module Geometry (T : TwoPointSets) where
  open Action.Construction T public using (half; sweep; rotate)
  mirror : Square.Square T → Square.Square T
  mirror = Jn.join→ (polar-swap T .fst) (λ x → x)
  mirror-half : (z : Square.Square T) → mirror (half z) ≡ half (mirror z)
  mirror-half (Jn.inl v) = refl
  mirror-half (Jn.inr v) = refl
  mirror-half (Jn.push v w i) = refl
  Equation : Bool → Square.Square T → Type₀
  Equation b z = cong mirror (sym (sweep b z)) ∙ mirror-half z
    ≡ sym (sweep (not b) (mirror z))

square-connected : (T : TwoPointSets) → isConnected 2 (Square.Square T)
square-connected T = PT.rec isPropIsContr
  (λ e → isConnectedRetractFromIso 2 (equivToIso e) (Sn.sphereConnected 1)) (square-circle T)

private
  PointLaw : (Bool → Bool) → Bool → Type₀
  PointLaw f b = cong (Jn.join→ f (λ x → x)) (sym (Square.Paths.left f b true)) ∙ refl
    ≡ sym (Square.Paths.left f (not b) (f true))
  literal : (b : Bool) → PointLaw not b
  literal true = sym (rUnit _)
    ∙ cong sym (congFunct (Jn.join→ not (λ x → x)) (Jn.push false false) (sym (Jn.push true false)))
  literal false = sym (rUnit _)
    ∙ cong sym (congFunct (Jn.join→ not (λ x → x)) (Jn.push false true) (sym (Jn.push true true)))
  point-law : (b : Bool) → Geometry.Equation two-point-origin b (Jn.inl true)
  point-law b = subst (λ f → PointLaw f b)
    (sym (funExt (Two.flip-bool (two-point-origin .snd)))) (literal b)
  origin-law : (b : Bool) (z : Square.Square two-point-origin)
    → Geometry.Equation two-point-origin b z
  origin-law b z = Tr.rec (Square.groupoid-square two-point-origin _ _ _ _)
    (λ p → subst (Geometry.Equation two-point-origin b) p (point-law b))
    (isConnectedPath 1 (square-connected two-point-origin) (Jn.inl true) z .fst)
  All : TwoPointSets → Type₀
  All T = (b : Bool) (z : Square.Square T) → Geometry.Equation T b z
  all-prop : (T : TwoPointSets) → isProp (All T)
  all-prop T = isPropΠ2 (λ _ _ → Square.groupoid-square T _ _ _ _)
  locally-origin : (T : TwoPointSets) → PT.∥ T ≡ two-point-origin ∥₁
  locally-origin T = PT.map (λ e → Σ≡Prop (λ _ → PT.squash₁) (ua e)) (T .snd)

mirror-sweep : (T : TwoPointSets) (b : Bool) (z : Square.Square T) → Geometry.Equation T b z
mirror-sweep T = PT.rec (all-prop T) (λ p → subst All (sym p) origin-law) (locally-origin T)

module Construction (T : TwoPointSets) where
  open Geometry T public using (mirror; mirror-half; rotate; half; sweep)
  mirror-rotate : (c : C) (z : Square.Square T)
    → mirror (rotate c z) ≡ rotate (conjugate c) (mirror z)
  mirror-rotate S.north z = refl
  mirror-rotate S.south z = mirror-half z
  mirror-rotate (S.merid S.north i) z j = compPath→Square
    (mirror-sweep T true z ∙ lUnit _) i j
  mirror-rotate (S.merid S.south i) z j = compPath→Square
    (mirror-sweep T false z ∙ lUnit _) i j
