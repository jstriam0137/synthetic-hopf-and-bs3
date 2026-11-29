{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.JoinPanelMap where

-- Mapping complete left-marked sections commutes with restriction and
-- gluing.  Endpoint equations remain fields of every panel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Selected.JoinPanels as J

private variable ℓA ℓB ℓP ℓQ : Level

module Mapping {A : Type ℓA} {B : Type ℓB}
  (P : Jn.join A B → Type ℓP) (p : (a : A) → P (Jn.inl a))
  (Q : Jn.join A B → Type ℓQ) (q : (a : A) → Q (Jn.inl a))
  (f : (x : Jn.join A B) → P x → Q x)
  (left : (a : A) → f (Jn.inl a) (p a) ≡ q a) where
  module Source = J.Cones P p
  module Target = J.Cones Q q

  relative : Source.Relative → Target.Relative
  relative u .fst x = f x (u .fst x)
  relative u .snd a = cong (f (Jn.inl a)) (u .snd a) ∙ left a

  panel : (b : B) → Source.Panel b → Target.Panel b
  panel b u .fst x = f (Source.include b x) (u .fst x)
  panel b u .snd a = cong (f (Jn.inl a)) (u .snd a) ∙ left a

  restrict : (u : Source.Relative) (b : B)
    → Target.restrict (relative u) b ≡ panel b (Source.restrict u b)
  restrict u b = refl

  preserves-restriction : (u : Source.Relative) (d : (b : B) → Source.Panel b)
    → ((b : B) → Source.restrict u b ≡ d b)
    → (b : B) → Target.restrict (relative u) b ≡ panel b (d b)
  preserves-restriction u d same b = cong (panel b) (same b)

  sew : (d : (b : B) → Source.Panel b)
    → relative (Source.sew d) ≡ Target.sew (λ b → panel b (d b))
  sew d = Target.compare (relative (Source.sew d)) (Target.sew (λ b → panel b (d b)))
    λ b → cong (panel b) (Source.restrict-sew d b)
      ∙ sym (Target.restrict-sew (λ b → panel b (d b)) b)
