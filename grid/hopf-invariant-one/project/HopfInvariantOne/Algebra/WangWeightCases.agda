{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangWeightCases where

-- Pure arithmetic dispatch for an occupied weight above three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq; lt; gt)
import Cubical.Data.Nat.Order as Ord
open import Cubical.Tactics.NatSolver using (solveℕ!)
import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.WangThirdMayFamilies as F
import HopfInvariantOne.Algebra.WangThirdMayWeights as Weights

two = λ (n : ℕ) → n + n
four = λ (n : ℕ) → two (two n)

module At (r q : ℕ) where
  private
    k = 5 + r
    w = 4 + q
    module W = Weights.At (suc r)
  data Choice : Type₀ where
    first : w ≡ 11 + two r → Choice
    shared : w ≡ 9 + two r → Choice
    odd-square : w ≡ 17 + four r → Choice
    mixed : w ≡ 13 + four r → Choice
    inside : (a b : ℕ) → a + b ≡ suc r → w ≡ 5 + two b → Choice

  initial : W.Weight w (F.fork 0) → Choice
  initial h = first (sym (N.+-zero w) ∙ h ∙ arith)
    where
    arith : 1 + two k ≡ 11 + two r
    arith = solveℕ!
  middle : W.Weight w (F.left 2) → Choice
  middle h = shared (N.inj-+m {m = 1} (h ∙ arith))
    where
    arith : two k ≡ (9 + two r) + 1
    arith = solveℕ!
  fork-one : W.Weight w (F.fork 1) → Choice
  fork-one h = shared (N.inj-+m {m = 2} (h ∙ arith))
    where
    arith : 1 + two k ≡ (9 + two r) + 2
    arith = solveℕ!
  interior : (a : ℕ) → W.Weight w (F.fork (2 + a)) → Choice
  interior a h with (4 + a) ≟ k
  ... | Ord.lt e = succeeds (<-weaken e)
    where
    succeeds : 4 + a ≤ k → Choice
    succeeds (b , witness) = inside a b matching (N.inj-+m {m = two (2 + a)}
      (h ∙ cong (λ n → 1 + two n) (sym matches) ∙ formula)) 
      where
      shift : 4 + (a + b) ≡ b + (4 + a)
      shift = solveℕ!
      matches = shift ∙ witness
      matching : a + b ≡ suc r
      matching = N.injSuc (N.injSuc (N.injSuc (N.injSuc matches)))
      formula : 1 + two (4 + (a + b)) ≡ (5 + two b) + two (2 + a)
      formula = solveℕ!
  ... | Ord.eq e = inside a 0 matching (N.inj-+m {m = two (2 + a)} (h ∙ cong (λ n → 1 + two n) (sym e) ∙ formula))
    where
    matching : a + 0 ≡ suc r
    matching = N.+-zero a ∙ N.injSuc (N.injSuc (N.injSuc (N.injSuc e)))
    formula : 1 + two (4 + a) ≡ 5 + two (2 + a)
    formula = solveℕ!
  ... | Ord.gt e = Empty.rec (<-irrefl impossible)
    where
    s = 2 + a
    small : k ≤ suc s
    small = pred-≤-pred e
    hi : 1 + two k ≤ 1 + two (suc s)
    hi = suc-≤-suc (≤-+-≤ small small)
    lo : 1 + two (suc s) < w + two s
    lo = q , solveℕ!
    impossible : 1 + two k < 1 + two k
    impossible = ≤<-trans hi (subst (1 + two (suc s) <_) h lo)
  square : W.Weight w F.odd-square → Choice
  square h = odd-square (N.inj-+m {m = 3} (h ∙ arith))
    where
    arith : four k ≡ (17 + four r) + 3
    arith = solveℕ!
  exceptional : W.Weight w F.mixed₁ → Choice
  exceptional h = mixed (N.inj-+m {m = 7} (h ∙ arith))
    where
    arith : four k ≡ (13 + four r) + 7
    arith = solveℕ!

  occupied : (f : F.Family) → W.Weight w f → Choice
  occupied (F.fork zero) = initial
  occupied (F.fork 1) = fork-one
  occupied (F.fork (suc (suc a))) = interior a
  occupied (F.left _) = middle
  occupied (F.right _) = middle
  occupied F.odd-square = square
  occupied F.mixed₁ = exceptional
  occupied F.mixed₂ = exceptional
  occupied F.mixed₃ = exceptional
