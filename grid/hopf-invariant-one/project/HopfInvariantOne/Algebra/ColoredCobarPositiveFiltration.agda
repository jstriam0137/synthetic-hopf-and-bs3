{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarPositiveFiltration where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap as Cobar

module At (A Color : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL)
  module D = Cobar.At A Color combine V twice
  module D₀ = Cobar.At A Color (λ _ _ → []) V twice

  tick : Slot A → ℕ → ℕ
  tick unit n = n
  tick (pos a) n = suc n
  count : D.Row → ℕ
  count [] = zero
  count ((u , d) ∷ xs) = tick u (count xs)
  private
    push-count : ∀ u {m n} → suc m ≡ n → suc (tick u m) ≡ tick u n
    push-count unit eq = eq
    push-count (pos a) eq = cong suc eq

    sum-zero : (g : A → V .fst) → (∀ a → g a ≡ 0g) → ∀ xs → D.total g xs ≡ 0g
    sum-zero g h [] = refl
    sum-zero g h (a ∷ as) = cong₂ _+_ (h a) (sum-zero g h as) ∙ +IdL 0g

    merge : ∀ (f : D.C) c u v e xs
      → (∀ d ys → suc (count ys) ≡ tick u (tick v (count xs)) → f d ys ≡ 0g)
      → D.product u v (λ w → f c ((w , e) ∷ xs)) ≡ D₀.product u v (λ w → f c ((w , e) ∷ xs))
    merge f c unit v e xs h = refl
    merge f c (pos a) unit e xs h = refl
    merge f c (pos a) (pos b) e xs h = sum-zero (λ z → f c ((pos z , e) ∷ xs))
      (λ z → h c ((pos z , e) ∷ xs) refl) (combine a b)

    tail : ∀ (f : D.C) c u d xs
      → (∀ e ys → suc (count ys) ≡ tick u (count xs) → f e ys ≡ 0g)
      → D.rest f c u d xs ≡ D₀.rest f c u d xs
    tail f c u d [] h = endpoint u
      where
      endpoint : ∀ v → D.endpoint v (f c []) ≡ D₀.endpoint v (f c [])
      endpoint unit = refl
      endpoint (pos a) = refl
    tail f c u d ((v , e) ∷ xs) h = cong₂ _+_ (merge f c u v e xs h)
      (tail (λ i ys → f c ((u , i) ∷ ys)) d v e xs
        (λ i ys p → h c ((u , i) ∷ ys) (push-count u p)))

  -- At a target with r positive slots, a possible discrepancy between
  -- the full differential and d₀ can only read sources with r−1
  -- positive slots. In particular they agree on gr^r.
  graded-boundary : ∀ (f : D.C) c xs
    → (∀ e ys → suc (count ys) ≡ count xs → f e ys ≡ 0g)
    → D.δ f c xs ≡ D₀.δ f c xs
  graded-boundary f c [] h = refl
  graded-boundary f c ((unit , d) ∷ xs) h = cong (f d xs +_) (tail f c unit d xs h)
  graded-boundary f c ((pos a , d) ∷ xs) h = cong (0g +_) (tail f c (pos a) d xs h)
