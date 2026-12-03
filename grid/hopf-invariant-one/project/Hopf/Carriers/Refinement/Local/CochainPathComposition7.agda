{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Refinement.Local.CochainPathComposition7 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core

module Construction {ℓ : Level}
  (C : Type ℓ) (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (X : Type ℓ) (U : C → Type ℓ) where

  module S = Core.Construction C pr le weak rank
  open S

  cellField : (p : C) (u : Certificate U p) → Cochain6 U X → Type ℓ
  cellField p u b = Σ X (λ x → res6 (includeFaces u) b ≡ const6 (Below p) x)

  observe : (p : C) (r : rank p ≡ 6) (u : Certificate U p) →
    Cochain7 U X → Σ (Cochain6 U X) (cellField p u)
  observe p r u c = lower7 c , layer7 c p r u

  pointwiseComposite : {x y z : Cochain7 U X} → x ≡ y → y ≡ z → x ≡ z
  pointwiseComposite a b i = cochain7 (lower7 ((a ∙ b) i))
    (λ p r u → snd ((cong (observe p r u) a ∙ cong (observe p r u) b) i))

  pointwiseRightUnit : {x y : Cochain7 U X} (a : x ≡ y) →
    a ≡ pointwiseComposite a refl
  pointwiseRightUnit a j i = cochain7 (lower7 (rUnit a j i))
    (λ p r u → snd (rUnit (cong (observe p r u) a) j i))

  pointwiseFill : {x y z : Cochain7 U X} (a : x ≡ y) (b : y ≡ z) →
    PathP (λ k → x ≡ b k) a (pointwiseComposite a b)
  pointwiseFill a b k i = cochain7 (lower7 (compPath-filler a b k i))
    (λ p r u → snd (compPath-filler
      (cong (observe p r u) a) (cong (observe p r u) b) k i))

  compositionAgrees : {x y z : Cochain7 U X} (a : x ≡ y) (b : y ≡ z) →
    a ∙ b ≡ pointwiseComposite a b
  compositionAgrees {x = x} a b j i = hcomp
    (λ k → λ { (j = i0) → compPath-filler a b k i
               ; (j = i1) → pointwiseFill a b k i
               ; (i = i0) → x
               ; (i = i1) → b k }) (a i)
