{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbePairIntegral where

-- For a pair of projective spaces, split off the restriction to one
-- axis and then divide by the Euler class along the other. The
-- remainders and quotients are unique. Iteration therefore specifies
-- integral representatives of all positive even classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open IsGroupHom

import Cubical.HITs.Truncation as Tr

open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import ProbeTwoReduction using (module M; module N)
import ProbeTwoReduction as Small
import ComplexProjectiveGysin as Single
import ProbePairGysin as Pair

module Step (n : ℕ) where
  private module A = Single.In (2 + n) using (ker; on-map; onto; step)
  private module D = Pair.In (2 + n) using (on-map; step)

  abstract
    quotient : (x : M.H (4 + n)) → Σ[ y ∈ M.H (2 + n) ] fst A.step y ≡ x
    quotient x = T.rec (λ { (a , p) (b , q) → Σ≡Prop (λ _ → ST.squash₂ _ _)
        (isInjective→isMono A.step A.ker (p ∙ sym q)) })
      (λ t → t) (A.onto x)

    single-step : (x : M.H (2 + n)) → M.Represents n x →
      M.Represents (2 + n) (fst A.step x)
    single-step x h = M.change (cong (λ y → M.cupH⁺ 2 (2 + n) y x) (snd e) ∙ sym (mul x))
      (M.times (fst e) n h)
      where
      e : M.Represents 0 Single.euler
      e = Small.one Single.euler
      mul : (t : M.H (2 + n)) → fst A.step t ≡ M.cupH⁺ 2 (2 + n) Single.euler t
      mul = ST.elim (λ _ → ST.isSetPathImplicit) A.on-map

    pair-step : (x : N.H (2 + n)) → N.Represents n x →
      N.Represents (2 + n) (fst D.step x)
    pair-step x h = N.change (cong (λ y → N.cupH⁺ 2 (2 + n) y x) (snd e) ∙ sym (mul x))
      (N.times (fst e) n h)
      where
      e : N.Represents 0 Pair.euler
      e = Small.two Pair.euler
      mul : (t : N.H (2 + n)) → fst D.step t ≡ N.cupH⁺ 2 (2 + n) Pair.euler t
      mul = ST.elim (λ _ → ST.isSetPathImplicit) D.on-map

    second : (x : M.H (2 + n)) → M.Represents n x →
      N.Represents n (Pair.pull (2 + n) x)
    second x (f , p) = (f ∘∙ (snd , refl)) , cong (Pair.pull (2 + n)) p

even : ℕ → ℕ
even zero = zero
even (suc n) = 2 + even n

abstract
  single : (k : ℕ) (x : M.H (2 + even k)) → M.Represents (even k) x
  single zero = Small.one
  single (suc k) x = M.change (snd r) (Step.single-step (even k) (fst r) (single k (fst r)))
    where
    r : Σ[ y ∈ M.H (2 + even k) ] fst (Single.In.step (2 + even k)) y ≡ x
    r = Step.quotient (even k) x

  pair : (k : ℕ) (x : N.H (2 + even k)) → N.Represents (even k) x
  pair zero = Small.two
  pair (suc k) x = N.change (sym (snd r))
    (N.sum (2 + even k)
      (Step.pair-step (even k) (fst r) (pair k (fst r)))
      (Step.second (2 + even k) (Pair.fst-coord (4 + even k) x)
        (single (suc k) (Pair.fst-coord (4 + even k) x))))
    where
    module A = Pair.In (2 + even k)
    r : Σ[ y ∈ N.H (2 + even k) ]
      x ≡ A.V._+_ (fst A.step y) (Pair.pull (4 + even k) (Pair.fst-coord (4 + even k) x))
    r = A.split x
