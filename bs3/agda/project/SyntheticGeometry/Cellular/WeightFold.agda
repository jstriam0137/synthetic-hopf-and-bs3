{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.WeightFold where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (if_then_else_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sum.Properties using (module ⊎Path)
open import Cubical.Data.SumFin.Base using (Fin; fzero; fsuc)
open import Cubical.Relation.Nullary using (Discrete; ¬_)
open import Cubical.Homotopy.Loopspace using (EH)
import Cubical.HITs.S1 as C
import SyntheticGeometry.Cellular.ChamberCollection as CC

private
  variable
    ℓX ℓF : Level

module Sum (X : Pointed ℓX) where
  open CC.Weights X public
  inverse : Weight → Weight
  inverse a q = sym (a q)
  unitl : (a : Weight) → plus zero-weight a ≡ a
  unitl a = funExt λ q → sym (lUnit (a q))
  unitr : (a : Weight) → plus a zero-weight ≡ a
  unitr a = funExt λ q → sym (rUnit (a q))
  invr : (a : Weight) → plus a (inverse a) ≡ zero-weight
  invr a = funExt λ q → rCancel (a q)
  comm : (a b : Weight) → plus a b ≡ plus b a
  comm a b = funExt λ q → EH {A = X} 0 (a q) (b q)
  associate : (a b c : Weight) → plus a (plus b c) ≡ plus (plus a b) c
  associate a b c = funExt λ q → assoc (a q) (b q) (c q)
  medial : (a b c d : Weight) → plus (plus a b) (plus c d) ≡ plus (plus a c) (plus b d)
  medial a b c d = sym (associate a b (plus c d))
    ∙ cong (plus a) (funExt λ q → exchange (b q) (c q) (d q))
    ∙ associate a c (plus b d)

  fold : (k : ℕ) → (Fin k → Weight) → Weight
  fold zero _ = zero-weight
  fold (suc k) a = plus (a fzero) (fold k (λ i → a (fsuc i)))
  split : (k : ℕ) (a b : Fin k → Weight)
    → fold k (λ i → plus (a i) (b i)) ≡ plus (fold k a) (fold k b)
  split zero _ _ = sym (unitl zero-weight)
  split (suc k) a b = cong (plus (plus (a fzero) (b fzero)))
    (split k (λ i → a (fsuc i)) (λ i → b (fsuc i)))
    ∙ medial (a fzero) (b fzero) (fold k (λ i → a (fsuc i))) (fold k (λ i → b (fsuc i)))
  zeros : (k : ℕ) → fold k (λ _ → zero-weight) ≡ zero-weight
  zeros zero = refl
  zeros (suc k) = cong (plus zero-weight) (zeros k) ∙ unitl zero-weight
  zeroed : (k : ℕ) (a : Fin k → Weight) → ((i : Fin k) → a i ≡ zero-weight)
    → fold k a ≡ zero-weight
  zeroed k a h = cong (fold k) (funExt h) ∙ zeros k
  one : (k : ℕ) (a : Fin k → Weight) (j : Fin k)
    → ((i : Fin k) → ¬ (i ≡ j) → a i ≡ zero-weight) → fold k a ≡ a j
  one zero _ ()
  one (suc k) a fzero off = cong (plus (a fzero))
    (zeroed k (λ i → a (fsuc i)) (λ i → off (fsuc i)
      (λ p → ⊎Path.inl≢inr tt i (sym p)))) ∙ unitr (a fzero)
  one (suc k) a (fsuc j) off = cong₂ plus
    (off fzero (⊎Path.inl≢inr tt j))
    (one k (λ i → a (fsuc i)) j
      (λ i ne → off (fsuc i) (λ p → ne (lower (⊎Path.encode (fsuc i) (fsuc j) p)))))
    ∙ unitl (a (fsuc j))

  module Index {F : Type ℓF} (dec : Discrete F) (k : ℕ) (enum : Fin k ≃ F) where
    indicator : F → Weight → F → Weight
    indicator u w f q = if CC.test dec u f then w q else zero-weight q
    sum-indicator : (u : F) (w : Weight) → fold k (λ i → indicator u w (fst enum i)) ≡ w
    sum-indicator u w = one k (λ i → indicator u w (fst enum i)) (invEq enum u) away
      ∙ cong (indicator u w) (secEq enum u)
      ∙ cong (λ b q → if b then w q else zero-weight q) (CC.test-self dec u)
      where
      away : (i : Fin k) → ¬ (i ≡ invEq enum u) → indicator u w (fst enum i) ≡ zero-weight
      away i ne = cong (λ b q → if b then w q else zero-weight q)
        (CC.test-other dec u (fst enum i)
          (λ p → ne (sym (retEq enum i) ∙ cong (invEq enum) (sym p))))
