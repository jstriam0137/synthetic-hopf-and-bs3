{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveLeadingAdmissiblePlan where

-- Starting with n projective generators, construct the actual greedy
-- mask of each admissible square whose excess is at most n.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Vec.Base using (replicate)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Digits
open import HopfInvariantOne.Algebra.ProjectiveLeadingExcess using (slots; support)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep
open import HopfInvariantOne.Algebra.ProjectiveLeadingPrefix

data Plan (n : ℕ) : W.Word → Heights n → Type₀ where
  start : Plan n [] (replicate 0)
  square : ∀ {w xs a f} → Plan n w xs → (next : Extension xs a f) → Plan n (a ∷ w) (apply xs (Extension.choice next))

private
  required : W.Word → ℕ
  required w = Digits.head w + Digits.head w
  Room : ℕ → ℕ → W.Word → Type₀
  Room n f w = Σ[ xs ∈ Heights n ] Plan n w xs × Profile xs f (required w)
  commute-slots : ∀ k s f → (k + s) + f ≡ s + (k + f)
  commute-slots k s f = solveℕ!

  on-digits : (n f : ℕ) (v : W.Word) → n ≡ slots v + f → Room n f (Digits.to-word v)
  on-digits n f [] p = replicate 0 , start , subst (λ z → Profile (replicate {n = n} 0) z 0) p (units n)
  on-digits n f (k ∷ v) p = apply xs (Extension.choice next) , square past next , Extension.profile next
    where
    old = Digits.to-word v
    prior = on-digits n (k + f) v (p ∙ commute-slots k (slots v) f)
    xs = prior .fst
    past = prior .snd .fst
    next : Extension xs (k + required old) f
    next = subst (λ a → Extension xs a f) (+-comm (required old) k) (extend (prior .snd .snd) k f refl)

admissible : (n : ℕ) (w : W.Word) (ad : W.Admissible w) (fits : W.excess w ≤ n) →
  Σ[ xs ∈ Heights n ] Plan n w xs × Profile xs (fits .fst) (required w)
admissible n w ad (f , p) = subst (Room n f) decode (on-digits n f (Digits.to-exponents w) room)
  where
  decode : Digits.to-word (Digits.to-exponents w) ≡ w
  decode = cong fst (Iso.sec (Digits.InDegree.iso (W.degree w)) (w , ad , refl))
  room : n ≡ slots (Digits.to-exponents w) + f
  room = sym p ∙ +-comm f (W.excess w) ∙ cong (_+ f) (sym (support w ad))
