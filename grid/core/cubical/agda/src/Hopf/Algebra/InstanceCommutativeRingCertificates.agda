{-# OPTIONS --safe --cubical #-}
-- Small structural additive certificates, without reflected polynomial goals.
module Hopf.Algebra.InstanceCommutativeRingCertificates where
open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_; _++_)
open import Cubical.Algebra.CommRing
import Cubical.Algebra.Ring.Properties as RingProperties

module Certificates {ℓ : Level} (R : CommRing ℓ) where
  open CommRingStr (snd R)
  open RingProperties.RingTheory (CommRing→Ring R)

  sum : List (fst R) → fst R
  sum [] = 0r
  sum (a ∷ as) = a + sum as

  accumulate : fst R → List (fst R) → fst R
  accumulate a [] = a
  accumulate a (b ∷ bs) = accumulate (a + b) bs

  accumulate-sum : (a : fst R) (as : List (fst R)) → accumulate a as ≡ a + sum as
  accumulate-sum a [] = sym (+IdR a)
  accumulate-sum a (b ∷ bs) = accumulate-sum (a + b) bs ∙ sym (+Assoc a b (sum bs))

  sum8 : (a b c d e f g h : fst R) → fst R
  sum8 a b c d e f g h = sum (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])

  flatten8 : (a b c d e f g h : fst R) →
    a + b + c + d + e + f + g + h ≡ sum8 a b c d e f g h
  flatten8 a b c d e f g h = accumulate-sum a (b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])

  sum8-cong : {a b c d e f g h a' b' c' d' e' f' g' h' : fst R} →
    a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → e ≡ e' → f ≡ f' → g ≡ g' → h ≡ h' →
    sum8 a b c d e f g h ≡ sum8 a' b' c' d' e' f' g' h'
  sum8-cong p q r s t u v w i = sum8 (p i) (q i) (r i) (s i) (t i) (u i) (v i) (w i)

  swap-adjacent : (before after : List (fst R)) (a b : fst R) →
    sum (before ++ (a ∷ b ∷ after)) ≡ sum (before ++ (b ∷ a ∷ after))
  swap-adjacent [] after a b = +Assoc-comm1 a b (sum after)
  swap-adjacent (c ∷ cs) after a b = cong (c +_) (swap-adjacent cs after a b)

  cancel-head : (a rest : fst R) → a + ((- a) + rest) ≡ rest
  cancel-head a rest = +Assoc a (- a) rest ∙ cong (_+ rest) (+InvR a) ∙ +IdL rest

  cancel-four : (a b c d : fst R) → sum8 a (- a) b (- b) c (- c) d (- d) ≡ 0r
  cancel-four a b c d = cancel-head a (sum (b ∷ (- b) ∷ c ∷ (- c) ∷ d ∷ (- d) ∷ [])) ∙
    cancel-head b (sum (c ∷ (- c) ∷ d ∷ (- d) ∷ [])) ∙
    cancel-head c (sum (d ∷ (- d) ∷ [])) ∙ cancel-head d 0r
