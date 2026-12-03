{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveMilnorForwardHistories where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ; injSuc; +-suc; +-zero) renaming (_+_ to _+ℕ_)
import Cubical.Data.List as L
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Tactics.CommRingSolver
import HopfInvariantOne.Algebra.ProjectiveMilnorSchedulePolynomial as Schedule
import HopfInvariantOne.Algebra.MilnorCoassociativity as Coassoc
import HopfInvariantOne.Algebra.MilnorProjection as M
import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep as Mask
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)

module At (R : CommRing ℓ-zero) (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (S : Type₀) (weight : S → R .fst) where
  open CommRingStr (R .snd)
  module Ring = RingTheory (CommRing→Ring R)
  module Powers = Exponentiation R
  module Q = Schedule.At R two-zero S weight using (module W; module C; module P; twist)
  module W = Q.W
  module C = Q.C
  A = R .fst
  mark : ℕ → ℕ → A
  mark zero zero = 1r
  mark zero (suc k) = 0r
  mark (suc s) zero = 0r
  mark (suc s) (suc k) = mark s k
  single : L.List S → ℕ → ℕ → A
  single L.[] start h = mark start h
  single (s L.∷ w) start h = single w start h + Q.twist s start · single w (suc start) h

  diagonal-input : ∀ {r} (f : ℕ → ℕ → A) → V.Vec ℕ r → V.Vec ℕ r → A
  diagonal-input f V.[] V.[] = 1r
  diagonal-input f (x V.∷ xs) (h V.∷ hs) = f x h · diagonal-input f xs hs
  masks : ∀ n → (Mask.Choices n → A) → A
  masks zero f = f V.[]
  masks (suc n) f = masks n (λ bs → f (true V.∷ bs)) + masks n (λ bs → f (false V.∷ bs))
  forward : ∀ {r} → L.List S → Mask.Heights r → Mask.Heights r → A
  forward L.[] xs hs = diagonal-input mark xs hs
  forward {r} (s L.∷ w) xs hs = masks r λ bs → weight s Powers.^ Mask.cost xs bs · forward w (Mask.apply xs bs) hs

  private
    scaled : ∀ n a f → masks n (λ cs → a · f cs) ≡ a · masks n f
    scaled zero a f = refl
    scaled (suc n) a f = cong₂ _+_ (scaled n a (λ cs → f (true V.∷ cs))) (scaled n a (λ cs → f (false V.∷ cs))) ∙ sym (·DistR+ a _ _)
    power : ∀ s h k → weight s Powers.^ (twoPower h +ℕ k) ≡ Q.twist s h · weight s Powers.^ k
    power s h k = sym (Powers.·-of-^-is-^-of-+ (weight s) (twoPower h) k)
      ∙ cong (_· weight s Powers.^ k) (Coassoc.Powers.power-as-frobenius R h (weight s))
    reorganize : ∀ a b c d → (a · b) · (c · d) ≡ (a · c) · (b · d)
    reorganize a b c d = solve! R
    reduce : ∀ {r} s (xs hs : Mask.Heights r) f →
      masks r (λ cs → weight s Powers.^ Mask.cost xs cs · diagonal-input f (Mask.apply xs cs) hs)
      ≡ diagonal-input (λ x h → f x h + Q.twist s x · f (suc x) h) xs hs
    reduce s V.[] V.[] f = ·IdL _
    reduce {suc r} s (x V.∷ xs) (h V.∷ hs) f = cong₂ _+_ raised stayed ∙ +Comm _ _ ∙ sym (·DistL+ _ _ _) ∙ cong ((f x h + Q.twist s x · f (suc x) h) ·_) (reduce s xs hs f)
      where
      tail = λ cs → weight s Powers.^ Mask.cost xs cs · diagonal-input f (Mask.apply xs cs) hs
      raised = cong (masks r) (funExt λ cs → cong (_· (f (suc x) h · diagonal-input f (Mask.apply xs cs) hs)) (power s x (Mask.cost xs cs))
        ∙ reorganize (Q.twist s x) (weight s Powers.^ Mask.cost xs cs) (f (suc x) h) _) ∙ scaled r (Q.twist s x · f (suc x) h) tail
      stayed = cong (masks r) (funExt λ cs → ·Assoc _ (f x h) _ ∙ cong (_· diagonal-input f (Mask.apply xs cs) hs) (·Comm _ (f x h)) ∙ sym (·Assoc _ _ _))
        ∙ scaled r (f x h) tail

  factor : ∀ {r} w (xs hs : Mask.Heights r) → forward w xs hs ≡ diagonal-input (single w) xs hs
  factor L.[] xs hs = refl
  factor {r} (s L.∷ w) xs hs = cong (masks r) (funExt λ cs → cong (weight s Powers.^ Mask.cost xs cs ·_) (factor w (Mask.apply xs cs) hs)) ∙ reduce s xs hs (single w)
