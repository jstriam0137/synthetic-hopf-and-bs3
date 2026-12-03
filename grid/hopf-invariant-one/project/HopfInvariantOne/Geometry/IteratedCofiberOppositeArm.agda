{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCofiberOppositeArm where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.IteratedCofiberInterchange as Change

module At {ℓ : Level} {A B C D : Type ℓ} (f : A → B) (g : A → C) (u : B → D) (v : C → D)
  (square : (a : A) → u (f a) ≡ v (g a)) where
  module O = Change.Construction f g u v square using
    (module First; module Second; module FirstBoundary; module SecondBoundary; first-order; second-order; interchange; common-comparison)
  module H = O.FirstBoundary using (comparison; cone-base; comparison-ambient; module RightCone)
  module V = O.SecondBoundary using (comparison; cone-base; comparison-ambient; module LeftCone)
  Horizontal = cofib O.First.relative
  Vertical = cofib O.Second.relative
  lift-arm : cofib v → cofib O.First.attachment
  lift-arm (inl tt) = inl tt
  lift-arm (inr d) = inr d
  lift-arm (push c t) = push (inr c) t
  quotient : cofib v → Vertical
  quotient = inr
  enter : cofib v → Horizontal
  enter (inl tt) = inl tt
  enter (inr d) = inr (inr d)
  enter (push c t) = push (inr c) t

  private
    middle : cofib v → Vertical
    middle (inl tt) = inl tt
    middle (inr d) = inr (inr d)
    middle (push c t) = V.LeftCone.normal c t
    second-face : (c : C) → PathP
      (λ s → V.cone-base s ≡ V.comparison-ambient (v c) s)
      (cong (V.comparison .fst) (push (inl c) ∙ refl)) (V.LeftCone.normal c)
    second-face c = subst (λ q → PathP (λ s → V.cone-base s ≡ V.comparison-ambient (v c) s)
      (cong (V.comparison .fst) q) (V.LeftCone.normal c)) (rUnit (push (inl c))) (V.LeftCone.face c)

    across : (x : cofib v) → O.second-order .fst .fst (lift-arm x) ≡ middle x
    across (inl tt) = V.cone-base
    across (inr d) = V.comparison-ambient d
    across (push c t) s = second-face c s t

    normalize : (x : cofib v) → middle x ≡ quotient x
    normalize (inl tt) = push (inl tt)
    normalize (inr d) = refl
    normalize (push c t) s = compPath-filler' (push (inl tt)) (cong quotient (push c)) (~ s) t

    first : (x : cofib v) → O.first-order .fst .fst (lift-arm x) ≡ enter x
    first (inl tt) = H.cone-base
    first (inr d) = H.comparison-ambient d
    first (push c t) s = H.RightCone.face c s t

    second : (x : cofib v) → O.second-order .fst .fst (lift-arm x) ≡ quotient x
    second x = across x ∙ normalize x

  inverse : (x : cofib v) → invEq (O.interchange .fst) (quotient x) ≡ enter x
  inverse x = cong (invEq (O.interchange .fst))
      (sym (second x) ∙ (λ t → O.common-comparison (~ t) .fst (lift-arm x)))
    ∙ retEq (O.interchange .fst) (O.first-order .fst .fst (lift-arm x)) ∙ first x
