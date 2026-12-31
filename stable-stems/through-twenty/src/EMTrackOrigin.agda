{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackOrigin where

-- Read the difference of two paths as a loop at their source.
-- Prefixing both paths carries this same loop to the new source.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM-gen; EM→ΩEM+1-gen; ΩEM+1→EM→ΩEM+1-gen; ΩEM+1→EM-gen-refl)
open import PointwiseAdem using (E)

module At (k : ℕ) where
  n = suc k
  A = E n
  B = E (suc n)
  turn : (x : B) → A → x ≡ x
  turn = EM→ΩEM+1-gen n
  δ : {x y : B} → (p q : x ≡ y) → A
  δ {x} p q = ΩEM+1→EM-gen n x (p ∙ sym q)
  abstract
    idle : (x : B) → turn x (0ₖ n) ≡ refl
    idle x = cong (turn x) (sym (ΩEM+1→EM-gen-refl n x)) ∙ ΩEM+1→EM→ΩEM+1-gen n x refl
    zero : {x y : B} (p : x ≡ y) → δ p p ≡ 0ₖ n
    zero {x} p = cong (ΩEM+1→EM-gen n x) (rCancel p) ∙ ΩEM+1→EM-gen-refl n x
    act : {x y : B} (p q : x ≡ y) → turn x (δ p q) ∙ q ≡ p
    act {x} p q = cong (_∙ q) (ΩEM+1→EM→ΩEM+1-gen n x (p ∙ sym q))
      ∙ sym (assoc p (sym q) q) ∙ cong (p ∙_) (lCancel q) ∙ sym (rUnit p)
    slide : {x y : B} (h : x ≡ y) (a : A) → turn x a ∙ h ≡ h ∙ turn y a
    slide {x} = J (λ y h → (a : A) → turn x a ∙ h ≡ h ∙ turn y a)
      (λ a → sym (rUnit (turn x a)) ∙ lUnit (turn x a))
    across : {x y z : B} (h : x ≡ y) (p q : y ≡ z) (a : A) →
      δ p q ≡ a → turn x a ∙ (h ∙ q) ≡ h ∙ p
    across {x} {y} h p q a e = assoc (turn x a) h q ∙ cong (_∙ q) (slide h a)
      ∙ sym (assoc h (turn y a) q)
      ∙ cong (h ∙_) (cong (λ i → turn y i ∙ q) (sym e) ∙ act p q)
