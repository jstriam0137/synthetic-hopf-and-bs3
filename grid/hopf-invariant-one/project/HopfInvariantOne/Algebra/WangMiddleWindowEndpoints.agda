{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.WangMiddleWindowEndpoints where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I
import HopfInvariantOne.Algebra.WangMiddleProjectedRows as W

private
  raise-high : (h x : ℕ) → I.raise h (h + x) ≡ suc (h + x)
  raise-high zero x = refl
  raise-high (suc h) x = cong suc (raise-high h x)
  above : (h n x : ℕ) → I.Gap.embed h n (h + x) ≡ h + (n + x)
  above h zero x = refl
  above h (suc n) x = cong (I.raise h) (above h n x) ∙ raise-high h (n + x) ∙ sym (N.+-suc h (n + x))

endpoint : (t a b : ℕ) → W.Window.k t a b ≡ (3 + t) + (a + b)
endpoint t a b = cong (I.Gap.embed 3 a) (cong (I.Gap.embed h b) (sym (N.+-zero h)) ∙ above h b 0 ∙ cong (h +_) (N.+-zero b))
  ∙ above 3 a (t + b) ∙ rearrange
  where
  h = 3 + t
  rearrange : 3 + (a + (t + b)) ≡ (3 + t) + (a + b)
  rearrange = solveℕ!

private
  keep₃ : (t b : ℕ) → I.Gap.embed (4 + t) b 3 ≡ 3
  keep₃ t zero = refl
  keep₃ t (suc b) = cong (I.raise (4 + t)) (keep₃ t b)
  keep₄ : (b : ℕ) → I.Gap.embed 5 b 4 ≡ 4
  keep₄ zero = refl
  keep₄ (suc b) = cong (I.raise 5) (keep₄ b)
center : (t a b : ℕ) → W.Window.G.emb (suc t) a b 3 ≡ 3 + a
center t a b = cong (I.Gap.embed 3 a) (keep₃ t b) ∙ above 3 a 0 ∙ cong (3 +_) (N.+-zero a)
next : (a b : ℕ) → W.Window.G.emb 2 a b 4 ≡ 3 + suc a
next a b = cong (I.Gap.embed 3 a) (keep₄ b) ∙ above 3 a 1 ∙ cong (3 +_) (N.+-suc a 0 ∙ cong suc (N.+-zero a))
