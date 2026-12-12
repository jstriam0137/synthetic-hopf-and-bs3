{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CircleConjugate where

-- Conjugation on the circle agrees with loop inversion after any based
-- map into a loop space. No H-map hypothesis is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathrEquiv; sym≡cong-sym)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (circle)
open import StemSeven.ProjectiveConjugate using (α; negated)

private
  reverse : S¹ → S¹
  reverse base = base
  reverse (loop i) = loop (~ i)

  unit : {X : Type₀} {e : X} (v : e ≡ e) → refl ≡ v →
    Σ[ u ∈ (v ≡ sym v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (sym q) (cong sym q))
  unit {e = e} v = J {x = refl {x = e}} (λ v _ →
    Σ[ u ∈ (v ≡ sym v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (sym q) (cong sym q)))
    (refl , sym≡cong-sym)

  natural : {X : Type₀} {e : X} (f : S¹ → e ≡ e) → f base ≡ refl →
    (a : S¹) → f (reverse a) ≡ sym (f a)
  natural f u base = fst (unit _ (sym u))
  natural f u (loop j) i = snd (unit _ (sym u)) (cong f loop) i j

  chart : S¹ ≃ typ (Ω BT)
  chart = compEquiv (invEquiv circle) (compPathrEquiv (sym (invEq circle base)))

  at-base : fst chart base ≡ refl
  at-base = rCancel _

abstract
  scale : {X : Type₀} {e : X} (f : typ (Ω BT) → e ≡ e) → f refl ≡ refl →
    (ω : typ (Ω BT)) → f (α ω) ≡ sym (f ω)
  scale f p ω = cong f (negated ω ∙ cong sym (sym path) ∙ sym (natural (fst chart) at-base a))
    ∙ natural (λ x → f (fst chart x)) (cong f at-base ∙ p) a ∙ cong (λ x → sym (f x)) path
    where
    a : S¹
    a = invEq chart ω
    path : fst chart a ≡ ω
    path = secEq chart ω
