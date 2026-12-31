{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMSecondarySquare where

-- A homotopy-commutative square followed by an operation null on
-- both outgoing maps. On the joint fibre the loop operation on the
-- comparison path is the difference of the two secondary values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM-gen)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; assocₖ; lCancelₖ; lUnitₖ; -ₖ_)
import EMTrackClass

module At (G : AbGroup ℓ-zero) (k : ℕ) {Y Z P : Type}
    (a : Y → P) (b : Z → P) (h : P → EMTrackClass.At.B G k)
    (base : EMTrackClass.At.B G k)
    (left : (y : Y) → h (a y) ≡ base)
    (right : (z : Z) → h (b z) ≡ base) where
  private module D = EMTrackClass.At G k using (A; combine; n; suffix; δ)
  value : {y : Y} {z : Z} → a y ≡ b z → D.A
  value {y} {z} t = D.δ (left y) (cong h t ∙ right z)

  abstract
    difference : {y : Y} {z : Z} (t s : a y ≡ b z) →
      value {y} {z} s ≡ value {y} {z} t +ₖ D.δ (cong h t) (cong h s)
    difference {y} {z} t s = D.combine (left y) (cong h t ∙ right z) (cong h s ∙ right z)
      ∙ cong (value {y} {z} t +ₖ_) (D.suffix (cong h t) (cong h s) (right z))

  module From (y₀ : Y) (z₀ : Z) (t₀ : a y₀ ≡ b z₀) where
    start = value {y₀} {z₀} t₀
    residual : {y : Y} {z : Z} → a y ≡ b z → D.A
    residual {y} {z} s = (-ₖ start) +ₖ value {y} {z} s

    module Over (y : Y) (z : Z) (p : y ≡ y₀) (q : z ≡ z₀) where
      route : a y ≡ b z
      route = cong a p ∙∙ t₀ ∙∙ sym (cong b q)
      loop : a y ≡ b z → b z ≡ b z
      loop s = sym route ∙ s
      abstract
        transported : start ≡ value {y} {z} route
        transported i = value {p (~ i)} {q (~ i)}
          (doubleCompPath-filler (cong a p) t₀ (sym (cong b q)) i)

        formula : (s : a y ≡ b z) →
          D.δ (cong h route) (cong h s) ≡ residual {y} {z} s
        formula s =
          let d = D.δ (cong h route) (cong h s)
          in sym (lUnitₖ D.n d) ∙ cong (_+ₖ d) (sym (lCancelₖ D.n start))
            ∙ sym (assocₖ D.n (-ₖ start) start d)
            ∙ cong ((-ₖ start) +ₖ_) (cong (_+ₖ d) transported ∙ sym (difference {y} {z} route s))

        free-loop : (s : a y ≡ b z) →
          ΩEM+1→EM-gen D.n (h (b z)) (cong h (loop s)) ≡ residual {y} {z} s
        free-loop s = cong (ΩEM+1→EM-gen D.n (h (b z))) (cong-∙ h (sym route) s) ∙ formula s
