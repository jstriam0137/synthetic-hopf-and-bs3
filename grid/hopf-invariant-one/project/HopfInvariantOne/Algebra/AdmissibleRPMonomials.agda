{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdmissibleRPMonomials where

-- K(F₂,1) has exactly one strict admissible variable. Its monomial
-- of any prescribed weight is the corresponding power of that variable.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.PolynomialCoefficients as P

strict-tail : ∀ a w → W.Admissible (a ∷ w) → W.degree w < a
strict-tail a [] h = h .fst
strict-tail a (b ∷ w) h = <≤-trans (<-+ˡ {k = b} (strict-tail b w (h .snd .snd))) (h .snd .fst)

empty-word : W.Strict 1
empty-word = [] , tt , zero-<suc
unique : (v : W.Strict 1) → empty-word ≡ v
unique ([] , _) = W.strict-ext refl
unique ((a ∷ w) , h , e) = Empty.rec (<-irrefl (≤<-trans (<→0<∸ a (W.degree w) (strict-tail a w h)) e))

weight : W.Strict 1 → ℕ
weight v = 1 + W.degree (v .fst)
M = FCM.FreeComMonoid (W.Strict 1)
deg = P.Degree.value (W.Strict 1) weight
power : ℕ → M
power zero = FCM.ε
power (suc n) = FCM.⟦ empty-word ⟧ FCM.· power n
product : ∀ a b → power a FCM.· power b ≡ power (a + b)
product zero b = FCM.identityₗ _
product (suc a) b = sym (FCM.assoc _ _ _) ∙ cong (FCM.⟦ empty-word ⟧ FCM.·_) (product a b)
reconstruct : ∀ m → power (deg m) ≡ m
reconstruct = FCM.ElimProp.f {B = λ m → power (deg m) ≡ m} (FCM.trunc _ _)
  (λ v → cong (λ u → power (weight u)) (sym (unique v)) ∙ FCM.identityᵣ FCM.⟦ empty-word ⟧ ∙ cong FCM.⟦_⟧ (unique v)) refl
  (λ {x} {y} px py → sym (product (deg x) (deg y)) ∙ cong₂ FCM._·_ px py)
power-degree : ∀ q → deg (power q) ≡ q
power-degree zero = refl
power-degree (suc q) = cong suc (power-degree q)
monomial : ∀ q → isContr (Σ[ m ∈ M ] deg m ≡ q)
monomial q = (power q , power-degree q) , λ { (m , d) → Σ≡Prop (λ _ → isSetℕ _ _) (cong power (sym d) ∙ reconstruct m) }
