{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorAdmissibleExponents where

-- Milnor's finite index change r_i = a_i - 2 a_(i+1). Vectors omit
-- trailing zero exponents. The isomorphism preserves exact internal degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.MilnorInternalGrading as M
import HopfInvariantOne.Algebra.AdemRewriting as Adem

head : W.Word → ℕ
head [] = 0
head (a ∷ w) = a

Trimmed : W.Word → Type₀
Trimmed [] = Unit
Trimmed (r ∷ []) = 0 < r
Trimmed (r ∷ s ∷ rs) = Trimmed (s ∷ rs)

trimmed-prop : (v : W.Word) → isProp (Trimmed v)
trimmed-prop [] = isPropUnit
trimmed-prop (r ∷ []) = isProp≤
trimmed-prop (r ∷ s ∷ rs) = trimmed-prop (s ∷ rs)

twice = λ (n : ℕ) → n + n
to-word : W.Word → W.Word
to-word [] = []
to-word (r ∷ v) = (r + twice (head (to-word v))) ∷ to-word v

to-exponents : W.Word → W.Word
to-exponents [] = []
to-exponents (a ∷ w) = (a ∸ twice (head w)) ∷ to-exponents w

private
  fit : (a : ℕ) (w : W.Word) → W.Fits a w → twice (head w) ≤ a
  fit a [] good = zero-≤
  fit a (b ∷ w) good = good
  restored : (w : W.Word) → W.Admissible w → to-word (to-exponents w) ≡ w
  restored [] ad = refl
  restored (a ∷ w) ad = cong₂ _∷_ (cong (λ z → (a ∸ twice (head w)) + twice (head z)) tail
    ∙ ≤-∸-+-cancel (fit a w (ad .snd .fst))) tail
    where tail = restored w (ad .snd .snd)
  exponents-restored : (v : W.Word) → to-exponents (to-word v) ≡ v
  exponents-restored [] = refl
  exponents-restored (r ∷ v) = cong₂ _∷_ (N.+∸ r (twice (head (to-word v)))) (exponents-restored v)
  canonical : (w : W.Word) → W.Admissible w → Trimmed (to-exponents w)
  canonical [] ad = tt
  canonical (a ∷ []) ad = ad .fst
  canonical (a ∷ b ∷ w) ad = canonical (b ∷ w) (ad .snd .snd)
  admissible-step : (r s : ℕ) (v : W.Word) → W.Admissible (to-word (s ∷ v)) → W.Admissible (to-word (r ∷ s ∷ v))
  admissible-step r s v tail = ≤-trans (tail .fst) (≤-trans (≤SumLeft {n = b} {k = b}) (≤SumRight {n = b + b} {k = r}))
    , ≤SumRight {n = b + b} {k = r} , tail
    where b = head (to-word (s ∷ v))
  admissible : (v : W.Word) → Trimmed v → W.Admissible (to-word v)
  admissible [] ad = tt
  admissible (r ∷ []) good = subst (0 <_) (sym (N.+-zero r)) good , tt , tt
  admissible (r ∷ s ∷ v) good = admissible-step r s v (admissible (s ∷ v) good)

degree : ℕ → W.Word → ℕ
degree i [] = 0
degree i (r ∷ v) = M.xiDegree (suc i) · r + degree (suc i) v

private
  expand : (k r b t : ℕ) → suc (k + k) · r + ((suc (k + k) + suc (k + k)) · b + t)
    ≡ (k + k) · (r + (b + b)) + ((r + (b + b)) + t)
  expand k r b t = solveℕ!
  zero-term : (k : ℕ) → 0 ≡ (k + k) · 0 + 0
  zero-term k = solveℕ!

  weight : (i : ℕ) (v : W.Word) → degree i v ≡ twice (M.xiDegree i) · head (to-word v) + W.degree (to-word v)
  weight i [] = zero-term (M.xiDegree i)
  weight i (r ∷ v) = cong (M.xiDegree (suc i) · r +_) (weight (suc i) v)
    ∙ expand (M.xiDegree i) r (head (to-word v)) (W.degree (to-word v))

degree-word : (v : W.Word) → degree 0 v ≡ W.degree (to-word v)
degree-word = weight 0

module InDegree (d : ℕ) where
  Exponents = Σ[ v ∈ W.Word ] Trimmed v × (degree 0 v ≡ d)
  private
    exponents-prop : (v : W.Word) → isProp (Trimmed v × (degree 0 v ≡ d))
    exponents-prop v = isProp× (trimmed-prop v) (N.isSetℕ _ _)
    word-prop : (w : W.Word) → isProp (W.Admissible w × (W.degree w ≡ d))
    word-prop w = isProp× (W.admissible-prop w) (N.isSetℕ _ _)
  iso : Iso Exponents (Adem.BasisWord d)
  Iso.fun iso (v , trim , e) = to-word v , admissible v trim , sym (degree-word v) ∙ e
  Iso.inv iso (w , good , e) = to-exponents w , canonical w good ,
    degree-word (to-exponents w) ∙ cong W.degree (restored w good) ∙ e
  Iso.sec iso (w , good , e) = Σ≡Prop word-prop (restored w good)
  Iso.ret iso (v , trim , e) = Σ≡Prop exponents-prop (exponents-restored v)
