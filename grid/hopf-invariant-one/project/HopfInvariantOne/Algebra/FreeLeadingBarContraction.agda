{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FreeLeadingBarContraction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)

module At (B : ℕ → AbGroup ℓ-zero) (δ : (r : ℕ) → AbGroupHom (B (suc r)) (B r))
  (initial : (x : B 1 .fst) → δ 0 .fst x ≡ AbGroupStr.0g (B 0 .snd))
  (twice : (r : ℕ) (x : B r .fst) → AbGroupStr._+_ (B r .snd) x x ≡ AbGroupStr.0g (B r .snd))
  (squared : (r : ℕ) (x : B (suc (suc r)) .fst) → δ r .fst (δ (suc r) .fst x) ≡ AbGroupStr.0g (B r .snd)) where
  private module G (r : ℕ) = AbGroupStr (B r .snd)
  F : ℕ → AbGroup ℓ-zero
  F r = dirProdAb (B r) (B (suc r))
  private
    head : (r : ℕ) → AbGroupHom (F r) (B r)
    head r = fst , makeIsGroupHom (λ _ _ → refl)
    positive : (r : ℕ) → AbGroupHom (F r) (B (suc r))
    positive r = snd , makeIsGroupHom (λ _ _ → refl)
  unit-leading : (r : ℕ) → AbGroupHom (B r) (F r)
  unit-leading r .fst x = x , G.0g (suc r)
  unit-leading r .snd = makeIsGroupHom λ x y i → G._+_ r x y , sym (G.+IdL (suc r) (G.0g (suc r))) i
  positive-leading : (r : ℕ) → AbGroupHom (B (suc r)) (F r)
  positive-leading r .fst x = G.0g r , x
  positive-leading r .snd = makeIsGroupHom λ x y i → sym (G.+IdL r (G.0g r)) i , G._+_ (suc r) x y
  private
    first : (r : ℕ) → AbGroupHom (F (suc r)) (B r)
    first r = compGroupHom (head (suc r)) (δ r)
    remaining : (r : ℕ) → AbGroupHom (F (suc r)) (B (suc r))
    remaining r = addGroupHom _ _ (head (suc r)) (compGroupHom (positive (suc r)) (δ (suc r)))
  d : (r : ℕ) → AbGroupHom (F (suc r)) (F r)
  d r .fst z = first r .fst z , remaining r .fst z
  d r .snd = makeIsGroupHom λ x y i → IsGroupHom.pres· (first r .snd) x y i , IsGroupHom.pres· (remaining r .snd) x y i
  on-unit : (r : ℕ) (x : B (suc r) .fst) → d r .fst (unit-leading (suc r) .fst x) ≡ (δ r .fst x , x)
  on-unit r x i = δ r .fst x , (cong (G._+_ (suc r) x) (IsGroupHom.pres1 (δ (suc r) .snd)) ∙ G.+IdR (suc r) x) i
  on-positive : (r : ℕ) (y : B (suc (suc r)) .fst) → d r .fst (positive-leading (suc r) .fst y) ≡ positive-leading r .fst (δ (suc r) .fst y)
  on-positive r y i = IsGroupHom.pres1 (δ r .snd) i , G.+IdL (suc r) (δ (suc r) .fst y) i
  augmentation = head 0
  augmentation-square : ∀ z → augmentation .fst (d 0 .fst z) ≡ G.0g 0
  augmentation-square z = initial (z .fst)
  boundary-square : ∀ r z → d r .fst (d (suc r) .fst z) ≡ AbGroupStr.0g (F r .snd)
  boundary-square r (x , y) i = squared r x i , (cong (G._+_ (suc r) (δ (suc r) .fst x))
    (IsGroupHom.pres· (δ (suc r) .snd) x (δ (suc (suc r)) .fst y) ∙ cong (G._+_ (suc r) _) (squared (suc r) y) ∙ G.+IdR (suc r) _) ∙ twice (suc r) _) i
  extra : (r : ℕ) → AbGroupHom (F r) (F (suc r))
  extra r = compGroupHom (positive r) (unit-leading (suc r))
  section = unit-leading 0
  covers : ∀ z → augmentation .fst (section .fst z) ≡ z
  covers _ = refl
  private
    cancel : ∀ r (x y : B r .fst) → G._+_ r y (G._+_ r x y) ≡ x
    cancel r x y = cong (G._+_ r y) (G.+Comm r x y) ∙ G.+Assoc r y y x ∙ cong (λ t → G._+_ r t x) (twice r y) ∙ G.+IdL r x
  bottom : ∀ z → AbGroupStr._+_ (F 0 .snd) (d 0 .fst (extra 0 .fst z)) (section .fst (augmentation .fst z)) ≡ z
  bottom (x , y) = cong (λ t → AbGroupStr._+_ (F 0 .snd) t (section .fst x)) (on-unit 0 y)
    ∙ (λ i → (cong (λ t → G._+_ 0 t x) (initial y) ∙ G.+IdL 0 x) i , G.+IdR 1 y i)
  contraction : ∀ r z → AbGroupStr._+_ (F (suc r) .snd) (d (suc r) .fst (extra (suc r) .fst z)) (extra r .fst (d r .fst z)) ≡ z
  contraction r (x , y) = cong (λ t → AbGroupStr._+_ (F (suc r) .snd) t (extra r .fst (d r .fst (x , y)))) (on-unit (suc r) y)
    ∙ (λ i → cancel (suc r) x (δ (suc r) .fst y) i , G.+IdR (suc (suc r)) y i)
  lift-bottom : ∀ z → augmentation .fst z ≡ G.0g 0 → d 0 .fst (extra 0 .fst z) ≡ z
  lift-bottom z p = sym (AbGroupStr.+IdR (F 0 .snd) _) ∙ cong (AbGroupStr._+_ (F 0 .snd) _) (sym (cong (section .fst) p ∙ IsGroupHom.pres1 (section .snd))) ∙ bottom z
  lift-cycle : ∀ r z → d r .fst z ≡ AbGroupStr.0g (F r .snd) → d (suc r) .fst (extra (suc r) .fst z) ≡ z
  lift-cycle r z p = sym (AbGroupStr.+IdR (F (suc r) .snd) _) ∙ cong (AbGroupStr._+_ (F (suc r) .snd) _) (sym (cong (extra r .fst) p ∙ IsGroupHom.pres1 (extra r .snd))) ∙ contraction r z
