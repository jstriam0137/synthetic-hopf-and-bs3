{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PairReflectionPoleAlgebra where

-- All vertices, four edges, the complete face, and both gauge comparison
-- paths vary during ordinary path induction.  The final all-point cube
-- is an explicit cubical term generated and checked by Agda.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import SyntheticGeometry.BS3.Selected.PointSaturation
import SyntheticGeometry.BS3.Selected.PairReflectionPoleDiagram as D

private
  variable ℓ ℓP : Level
  flat : {T : Type ℓ} {x : T}
    (P : (p : x ≡ x) → refl ∙ refl ≡ p ∙ refl → Type ℓP)
    → P refl refl → (p : x ≡ x) (h : refl ∙ refl ≡ p ∙ refl) → P p h
  flat {x = x} P initial p h = subst (λ q → P (q .fst) (sym (q .snd)))
    (isContr→isProp ((compPathr-isEquiv (refl {x = x})) .equiv-proof (refl ∙ refl))
      (refl , refl) (p , sym h)) initial

module Unit {T : Type ℓ} (x : T) where
  module U = D.Diagram (refl {x = x}) refl refl refl refl
    (refl ∙ refl) (refl ∙ refl ∙ refl) refl refl

  private
    left right : I → I → I → T
    left r i j = saturatePointValue x x x r (U.left i j)
    right r i j = saturatePointValue x x x r (U.right i j)

  proof : U.Conclusion
  proof h i j = hcomp (λ r → λ
    { (h = i0) → left r i j
    ; (h = i1) → right r i j
    ; (i = i0) → left r i0 j
    ; (i = i1) → left r i1 j
    ; (j = i0) → x
    ; (j = i1) → x
    }) x

module Proof {T : Type ℓ} {a : T} where
  Core : {b c d : T} (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ c)
    (face : p ∙ q ≡ r ∙ s) → Type ℓ
  Core p q r s face = D.Diagram.Conclusion p q r s face
    (q ∙ refl) (r ∙ refl ∙ refl) refl refl

  private
    after-s : {d : T} (s : d ≡ a) (r : a ≡ d)
      (face : refl ∙ refl ≡ r ∙ s) → Core refl refl r s face
    after-s s = J
      (λ d t → (r : a ≡ d) (face : refl ∙ refl ≡ r ∙ sym t)
        → Core refl refl r (sym t) face)
      (flat (λ r face → Core refl refl r refl face) (Unit.proof a)) (sym s)

    after-q : {c d : T} (q : a ≡ c) (r : a ≡ d) (s : d ≡ c)
      (face : refl ∙ q ≡ r ∙ s) → Core refl q r s face
    after-q q = J
      (λ c q → {d : T} (r : a ≡ d) (s : d ≡ c)
        (face : refl ∙ q ≡ r ∙ s) → Core refl q r s face)
      (λ r s face → after-s s r face) q

  core : {b c d : T} (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ c)
    (face : p ∙ q ≡ r ∙ s) → Core p q r s face
  core p = J
    (λ b p → {c d : T} (q : b ≡ c) (r : a ≡ d) (s : d ≡ c)
      (face : p ∙ q ≡ r ∙ s) → Core p q r s face)
    after-q p

  run : {b c d : T} (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ c)
    (face : p ∙ q ≡ r ∙ s) (q₀ : b ≡ c) (r₀ : a ≡ d)
    (outgoing : q₀ ≡ q ∙ refl) (incoming : r₀ ≡ r ∙ refl ∙ refl)
    → D.Diagram.Conclusion p q r s face q₀ r₀ outgoing incoming
  run {d = d} p q r s face q₀ r₀ outgoing incoming = J
    (λ q₀ u → (r₀ : a ≡ d) (incoming : r₀ ≡ r ∙ refl ∙ refl)
      → D.Diagram.Conclusion p q r s face q₀ r₀ (sym u) incoming)
    (λ r₀ incoming → J
      (λ r₀ u → D.Diagram.Conclusion p q r s face (q ∙ refl) r₀ refl (sym u))
      (core p q r s face) (sym incoming))
    (sym outgoing) r₀ incoming
