{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProjectiveSquare where

-- Both original directed semicircles on an unordered sign square.
-- Only proposition-valued coherence is descended from a local labelling.
open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; true; false; not; if_then_else_)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.S1 as S1
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; two-point-origin)
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
open import SyntheticGeometry.BS3.Polar.Directions using (square-circle)
import SyntheticGeometry.BS3.TwoPointSymmetry as Two

Square : TwoPointSets → Type₀
Square T = J.join (T .fst) (T .fst)

groupoid-square : (T : TwoPointSets) → isGroupoid (Square T)
groupoid-square T = PT.rec isPropIsGroupoid
  (λ e → isOfHLevelRetractFromIso 3 (equivToIso e) S1.isGroupoidS¹) (square-circle T)

module Paths {V : Type₀} (flip : V → V) where
  half : J.join V V → J.join V V
  half = J.join→ flip flip
  left : Bool → (v : V) → half (J.inl v) ≡ J.inl v
  left b v = J.push (flip v) (if b then flip v else v)
    ∙ sym (J.push v (if b then flip v else v))
  right : Bool → (v : V) → half (J.inr v) ≡ J.inr v
  right b v = sym (J.push (if b then v else flip v) (flip v))
    ∙ J.push (if b then v else flip v) v
  Equation : Bool → V → V → Type₀
  Equation b v w = cong half (J.push v w) ∙ right b w ≡ left b v ∙ J.push v w
  All : Type₀
  All = (b : Bool) (v w : V) → Equation b v w

private
  cancel-start : ∀ {ℓ} {A : Type ℓ} {x y z : A} (p : x ≡ y) (q : x ≡ z)
    → p ∙ (sym p ∙ q) ≡ q
  cancel-start p q = assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)
  cancel-end : ∀ {ℓ} {A : Type ℓ} {x y z : A} (p : x ≡ y) (q : z ≡ y)
    → (p ∙ sym q) ∙ q ≡ p
  cancel-end p q = sym (assoc p (sym q) q) ∙ cong (p ∙_) (lCancel q) ∙ sym (rUnit p)
  cancel-pair : ∀ {ℓ} {A : Type ℓ} {x y z : A} (p : x ≡ y) (q : x ≡ z) (r : z ≡ z)
    → p ∙ (sym p ∙ q) ≡ (q ∙ sym r) ∙ r
  cancel-pair p q r = cancel-start p q ∙ sym (cancel-end q r)

  literal : Paths.All not
  literal true true true = assoc (J.push false false) (sym (J.push true false)) (J.push true true)
  literal true true false = cancel-start (J.push false true) (J.push false false)
    ∙ sym (cancel-end (J.push false false) (J.push true false))
  literal true false true = cancel-start (J.push true false) (J.push true true)
    ∙ sym (cancel-end (J.push true true) (J.push false true))
  literal true false false = assoc (J.push true true) (sym (J.push false true)) (J.push false false)
  literal false true true = cancel-start (J.push false false) (J.push false true)
    ∙ sym (cancel-end (J.push false true) (J.push true true))
  literal false true false = assoc (J.push false true) (sym (J.push true true)) (J.push true false)
  literal false false true = assoc (J.push true false) (sym (J.push false false)) (J.push false true)
  literal false false false = cancel-start (J.push true true) (J.push true false)
    ∙ sym (cancel-end (J.push true false) (J.push false false))

  at-origin : Paths.All (polar-swap two-point-origin .fst)
  at-origin = subst Paths.All (sym (funExt (Two.flip-bool (two-point-origin .snd)))) literal

  All : TwoPointSets → Type₀
  All T = Paths.All (polar-swap T .fst)
  all-prop : (T : TwoPointSets) → isProp (All T)
  all-prop T = isPropΠ3 (λ _ _ _ → groupoid-square T _ _ _ _)
  locally-origin : (T : TwoPointSets) → PT.∥ T ≡ two-point-origin ∥₁
  locally-origin T = PT.map (λ e → Σ≡Prop (λ _ → PT.squash₁) (ua e)) (T .snd)

  equations : (T : TwoPointSets) → All T
  equations T = PT.rec (all-prop T) (λ p → subst All (sym p) at-origin) (locally-origin T)

module Construction (T : TwoPointSets) where
  open Paths (polar-swap T .fst) public using (half; left; right)
  sweep : (b : Bool) (z : Square T) → half z ≡ z
  sweep b (J.inl v) = left b v
  sweep b (J.inr v) = right b v
  sweep b (J.push v w i) j = compPath→Square (equations T b v w) i j
