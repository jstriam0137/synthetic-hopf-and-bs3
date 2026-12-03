{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeRouteFold where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; ⊕-identityʳ)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.CosimplicialDifferential as S
import HopfInvariantOne.Algebra.SquarefreeBlockRoutes as Routes

private
  module Sum = S.Summation Scalars using (sumFin; sum-cong; sum-additive)
  none : ∀ b (h : F.Fin b → Bool) → (∀ i → h i ≡ false) → Sum.sumFin b h ≡ false
  none zero h off = refl
  none (suc b) h off = cong₂ _⊕_ (off F.zero) (none b _ (λ i → off (F.suc i)))
  one : ∀ {b} (j : F.Fin b) (h : F.Fin b → Bool) →
    (∀ i → (i ≡ j → E.⊥) → h i ≡ false) → Sum.sumFin b h ≡ h j
  one {suc b} F.zero h off = cong (h F.zero ⊕_) (none b _ (λ i → off (F.suc i) F.snotz)) ∙ ⊕-identityʳ _
  one {suc b} (F.suc j) h off = cong₂ _⊕_ (off F.zero F.znots)
    (one j (λ i → h (F.suc i)) (λ i ne → off (F.suc i) (λ e → ne (F.injSucFin e))))

module With (b : ℕ) where
  open Routes.With b using (Route; fold)
  parity : ∀ {n} (m : Mask n) → (Route m → Bool) → Bool
  parity m = fold m Scalars
  additive : ∀ {n} (m : Mask n) (f g : Route m → Bool) →
    parity m (λ r → f r ⊕ g r) ≡ parity m f ⊕ parity m g
  additive {zero} tt f g = refl
  additive {suc n} (false , m) f g = additive m f g
  additive {suc n} (true , m) f g = Sum.sum-cong b _ _ (λ i → additive m (f ∘ (i ,_)) (g ∘ (i ,_)))
    ∙ Sum.sum-additive b _ _
  zeros : ∀ {n} (m : Mask n) (f : Route m → Bool) → (∀ r → f r ≡ false) → parity m f ≡ false
  zeros {zero} tt f off = off tt
  zeros {suc n} (false , m) f off = zeros m f off
  zeros {suc n} (true , m) f off = none b _ (λ i → zeros m (f ∘ (i ,_)) (off ∘ (i ,_)))
  single : ∀ {n} (m : Mask n) (r : Route m) (f : Route m → Bool) →
    (∀ s → (s ≡ r → E.⊥) → f s ≡ false) → parity m f ≡ f r
  single {zero} tt tt f off = refl
  single {suc n} (false , m) r f off = single m r f off
  single {suc n} (true , m) (i , r) f off = one i _ (λ j ne → zeros m (f ∘ (j ,_))
    (λ s → off (j , s) (λ e → ne (cong fst e)))) ∙ single m r (f ∘ (i ,_))
    (λ s ne → off (i , s) (λ e → ne (cong snd e)))
