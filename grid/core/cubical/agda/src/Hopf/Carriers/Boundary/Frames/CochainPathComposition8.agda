{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Frames.CochainPathComposition8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Boundary.Frames.FrameComposition as Frames

module Construction {ℓ : Level}
  (C : Type ℓ) (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (X : Type ℓ) (U : C → Type ℓ) where

  module S = Core.Construction C pr le weak rank
  open S

  cellField : (p : C) (u : Certificate U p) → Cochain7 U X → Type ℓ
  cellField p u b = Σ X (λ x → res7 (includeFaces u) b ≡ const7 (Below p) x)

  Index = Σ C (λ p → Σ (rank p ≡ 7) (λ _ → Certificate U p))
  module G = Frames.Construction (Cochain7 U X) Index
    (λ t → cellField (fst t) (snd (snd t)))

  pack : Cochain8 U X → G.Frame
  pack z = G.frame (lower8 z) (λ t → layer8 z (fst t) (fst (snd t)) (snd (snd t)))
  unpack : G.Frame → Cochain8 U X
  unpack z = cochain8 (G.lower z) (λ p r u → G.cells z (p , r , u))

  pointwiseComposite : {x y z : Cochain8 U X} → x ≡ y → y ≡ z → x ≡ z
  pointwiseComposite a b = cong unpack (G.composite (cong pack a) (cong pack b))

  abstract
    compositionAgrees : {x y z : Cochain8 U X} (a : x ≡ y) (b : y ≡ z) →
      a ∙ b ≡ pointwiseComposite a b
    compositionAgrees a b = G.mapAgreement unpack (cong pack a) (cong pack b)
