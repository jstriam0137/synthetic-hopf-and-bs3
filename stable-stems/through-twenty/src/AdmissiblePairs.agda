{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdmissiblePairs where

-- The admissible basis splits into pairs (w,w1). In each pair the
-- first word can be extended and the second cannot. This is a
-- degree-independent statement, with the empty word in the first pair.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc; injSuc; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List using ([]; _∷_; _++_; snoc-inj₁)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.AdmissibleWords using
  (Word; degree; Fits; Admissible; admissible-prop)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)

append : Word → Word
append w = w ++ (1 ∷ [])

Open : Word → Type
Open w = Admissible (append w)

Closed : Word → Type
Closed w = Σ[ v ∈ Word ] append v ≡ w

private
  strip-fits : (a : ℕ) (w : Word) → Fits a (append w) → Fits a w
  strip-fits a [] p = tt
  strip-fits a (b ∷ v) p = p

strip : (w : Word) → Open w → Admissible w
strip [] h = tt
strip (a ∷ w) (t , p , q) = t , strip-fits a w p , strip w q

once : (w : Word) → Open (append w) → Empty.⊥
once [] (_ , p , _) = ¬-<-zero (pred-≤-pred p)
once (a ∷ w) (_ , _ , p) = once w p

apart : (w : Word) → Open w → Closed w → Empty.⊥
apart w p (v , q) = once v (subst Open (sym q) p)

classify : (w : Word) → Admissible w → Open w ⊎ Closed w
classify [] h = inl (zero-<suc , tt , tt)
classify (zero ∷ []) (h , _) = Empty.rec (¬-<-zero h)
classify (1 ∷ []) h = inr ([] , refl)
classify (suc (suc a) ∷ []) (p , _) =
  inl (p , suc-≤-suc (suc-≤-suc zero-≤) , zero-<suc , tt , tt)
classify (a ∷ b ∷ w) (p , q , r) with classify (b ∷ w) r
... | inl t = inl (p , q , t)
... | inr (v , e) = inr (a ∷ v , cong (a ∷_) e)

weight : (w : Word) → degree (append w) ≡ suc (degree w)
weight [] = refl
weight (a ∷ w) = cong (a +_) (weight w) ∙ +-suc a _

letter : {r : ℕ} (u : BasisWord r) → Open (fst u) → BasisWord (suc r)
letter (w , _ , e) p = append w , p , weight w ∙ cong suc e

erase : {r : ℕ} (u : BasisWord (suc r)) → Closed (fst u) → BasisWord r
erase (w , a , e) (v , p) =
  v , strip v (subst Admissible (sym p) a) , injSuc (sym (weight v) ∙ cong degree p ∙ e)

basis-path : {r : ℕ} (u v : BasisWord r) → fst u ≡ fst v → u ≡ v
basis-path u v = Σ≡Prop λ w → λ x y i →
  admissible-prop w (fst x) (fst y) i , isSetℕ _ _ (snd x) (snd y) i

erase-letter : {r : ℕ} (u : BasisWord r) (p : Open (fst u)) (c : Closed (append (fst u))) →
  erase (letter u p) c ≡ u
erase-letter u p (v , e) = basis-path _ _ (snoc-inj₁ {xs = v} {ys = fst u} e)
