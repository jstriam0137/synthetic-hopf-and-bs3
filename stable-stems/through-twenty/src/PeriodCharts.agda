{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PeriodCharts where

-- Periods transported along finite-product charts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; idGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Period)

abstract
  along : {A B : Group₀} (d : ℕ) (e : GroupEquiv A B) → Killed d A → Killed d B
  along {A} {B} d e f x = subst (Period d B) (secEq (fst e) x)
    (send {n = d} (GroupEquiv→GroupHom e) (invEq (fst e) x) (f _))

  times : {A : Group₀} (k n : ℕ) → Killed n A → Killed (k · n) A
  times {A} k n h x = multiply A x k n ∙ cong (pos k ℤ[ A ]·_) (h x) ∙ rUnitℤ· A (pos k)

  period : (n k : ℕ) → Killed (k · suc n) (C (suc n))
  period n k = times {C (suc n)} k (suc n) (Chart.period n _ idGroupEquiv)

  both : {A B : Group₀} (d : ℕ) → Killed d A → Killed d B → Killed d (A ⊕ B)
  both {A} {B} d p q x = ≡-×
    (homPresℤ· a x (pos d) ∙ p (fst x)) (homPresℤ· b x (pos d) ∙ q (snd x))
    where
    a : GroupHom (A ⊕ B) A
    a = fst , makeIsGroupHom (λ _ _ → refl)
    b : GroupHom (A ⊕ B) B
    b = snd , makeIsGroupHom (λ _ _ → refl)
