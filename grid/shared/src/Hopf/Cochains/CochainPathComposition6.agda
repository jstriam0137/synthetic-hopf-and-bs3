{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.CochainPathComposition6 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Carriers.Boundary.Frames.FrameComposition as Frames

module Construction {ℓ : Level}
  (C : Type ℓ) (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (X : Type ℓ) (U : C → Type ℓ) where

  module S = Core.Construction C pr le weak rank
  open S

  cellField : (p : C) (u : Certificate U p) → Cochain5 U X → Type ℓ
  cellField p u b = Σ X (λ x → res5 (includeFaces u) b ≡ const5 (Below p) x)

  observe : (p : C) (r : rank p ≡ 5) (u : Certificate U p) →
    Cochain6 U X → Σ (Cochain5 U X) (cellField p u)
  observe p r u c = lower6 c , layer6 c p r u

  Index = Σ C (λ p → Σ (rank p ≡ 5) (λ _ → Certificate U p))
  module G = Frames.Construction (Cochain5 U X) Index
    (λ t → cellField (fst t) (snd (snd t)))

  pack : Cochain6 U X → G.Frame
  pack z = G.frame (lower6 z) (λ t → layer6 z (fst t) (fst (snd t)) (snd (snd t)))
  unpack : G.Frame → Cochain6 U X
  unpack z = cochain6 (G.lower z) (λ p r u → G.cells z (p , r , u))

  pointwiseComposite : {x y z : Cochain6 U X} → x ≡ y → y ≡ z → x ≡ z
  pointwiseComposite a b = cong unpack (G.composite (cong pack a) (cong pack b))

  pointwiseRightUnit : {x y : Cochain6 U X} (a : x ≡ y) →
    a ≡ pointwiseComposite a (λ _ → y)
  pointwiseRightUnit a j i = unpack (G.pointwiseRightUnit (cong pack a) j i)

  pointwiseFill : {x y z : Cochain6 U X} (a : x ≡ y) (b : y ≡ z) →
    PathP (λ k → x ≡ b k) a (pointwiseComposite a b)
  pointwiseFill a b k i = unpack (G.pointwiseFill (cong pack a) (cong pack b) k i)

  compositionAgrees : {x y z : Cochain6 U X} (a : x ≡ y) (b : y ≡ z) →
    a ∙ b ≡ pointwiseComposite a b
  compositionAgrees a b = G.mapAgreement unpack (cong pack a) (cong pack b)
