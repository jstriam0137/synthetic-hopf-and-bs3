{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseLocalLayer where

-- Identify the actual two-arm staircase step with its original grid
-- square, then apply the specified total-cofiber equivalence. The glue
-- calculation includes the identity and associativity path terms.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Vertical
import HopfInvariantOne.Geometry.TotalCofiberBoundary as Total
import HopfInvariantOne.Geometry.TransportConeFace as Face
import HopfInvariantOne.Geometry.CofiberEquivalence as Change

private
  cong-five : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} (F : X → Y)
    {a b c d e f : X}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f)
    → cong F (p ∙ q ∙ r ∙ s ∙ t)
      ≡ cong F p ∙ cong F q ∙ cong F r ∙ cong F s ∙ cong F t
  cong-five F p q r s t = cong-∙ F p (q ∙ r ∙ s ∙ t)
    ∙ cong (cong F p ∙_) (cong-∙ F q (r ∙ s ∙ t)
      ∙ cong (cong F q ∙_) (cong-∙ F r (s ∙ t)
        ∙ cong (cong F r ∙_) (cong-∙ F s t)))

  erase-units : ∀ {ℓ} {X : Type ℓ} {a b : X} (p : a ≡ b)
    → refl ∙ p ∙ refl ∙ refl ∙ refl ≡ p
  erase-units p =
    cong (λ q → refl ∙ p ∙ refl ∙ q) (sym (rUnit refl))
    ∙ cong (λ q → refl ∙ p ∙ q) (sym (rUnit refl))
    ∙ cong (refl ∙_) (sym (rUnit p)) ∙ sym (lUnit p)

module Construction {ℓ : Level} (grid : Stair.Grid ℓ) (i j : ℕ) where
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  module S = Stair.Construction grid
  module V = Vertical.Construction grid

  module T = Total.Construction
    (h i (suc j) .fst) (v (suc i) j .fst) (v i j .fst) (h i j .fst)
    (λ x k → square i j (~ k) .fst x)

  private
    first-zero : (x : typ (D (suc i) j))
      → (λ k → S.horizontal-first 0 i j k .fst x) ≡ refl
    first-zero x = cong-∙ (λ q → q .fst x) (∘∙-idˡ (h i j))
      (sym (∘∙-idʳ (h i j))) ∙ sym (rUnit refl)

  glue-normalization : (x : typ (D (suc i) (suc j)))
    → (λ k → S.step-cocone 0 i j .snd .snd k .fst x)
      ≡ (λ k → square i j (~ k) .fst x)
  glue-normalization x =
    cong-five (λ q → q .fst x)
      (∘∙-assoc (S.first 0 i j) (v i j) (h i (suc j)))
      (cong (S.first 0 i j ∘∙_) (sym (square i j)))
      (sym (∘∙-assoc (S.first 0 i j) (h i j) (v (suc i) j)))
      (cong (_∘∙ v (suc i) j) (sym (S.horizontal-first 0 i j)))
      (∘∙-assoc (h i j) (S.first 0 (suc i) j) (v (suc i) j))
    ∙ cong (λ q → refl ∙ (λ k → square i j (~ k) .fst x) ∙ refl ∙ sym q ∙ refl)
        (first-zero (v (suc i) j .fst x))
    ∙ erase-units (λ k → square i j (~ k) .fst x)

  underlying-step : S.step 0 i j .fst ≡ T.T.attachment
  underlying-step = funExt λ
    { (inl x) → refl
    ; (inr x) → refl
    ; (push x k) → λ t → glue-normalization x t k
    }

  private
    module E = Change.Construction (S.step 0 i j .fst) T.T.attachment
      (idEquiv _) (idEquiv _) (funExt⁻ underlying-step)

  equivalence : cofib∙ (S.step 0 i j .fst) ≃∙ V.Cell i j
  equivalence = compEquiv∙ E.cofiberEquiv T.equivalence

  module LeftFace (x : typ (D i (suc j))) where
    module H = T.LeftCone x
    source : Path (cofib (S.step 0 i j .fst)) (inl tt) (inr (v i j .fst x))
    source = push (inl x)
    private
      raw : Path (cofib T.T.attachment) (inl tt) (inr (v i j .fst x))
      raw = push (inl x)
      change : cong (E.cofiberEquiv .fst .fst) source ≡ raw
      change = sym (rUnit raw)
    face = Face.pull (E.cofiberEquiv .fst .fst) (T.comparison .fst) source raw change
      T.cone-base (T.comparison-ambient (v i j .fst x)) H.normal H.face

  module RightFace (x : typ (D (suc i) j)) where
    module H = T.RightCone x
    source : Path (cofib (S.step 0 i j .fst)) (inl tt) (inr (h i j .fst x))
    source = push (inr x)
    private
      raw : Path (cofib T.T.attachment) (inl tt) (inr (h i j .fst x))
      raw = push (inr x)
      change : cong (E.cofiberEquiv .fst .fst) source ≡ raw
      change = sym (rUnit raw)
    face = Face.pull (E.cofiberEquiv .fst .fst) (T.comparison .fst) source raw change
      T.cone-base (T.comparison-ambient (h i j .fst x)) H.normal H.face
