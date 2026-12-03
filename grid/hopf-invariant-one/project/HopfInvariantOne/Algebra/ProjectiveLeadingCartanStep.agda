{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep where

-- In projective Cartan expansions the exponents are 2^h. The
-- candidate increments all heights in an initial segment. At each
-- fixed square degree it has exactly one predecessor term and mask
-- among terms at or below the given leading vector.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; inj-m+; snotz; m+n≡0→m≡0×n≡0)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-suc; suc-≤-suc; ¬-<-zero)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
open import HopfInvariantOne.Algebra.MilnorInternalGrading using (xiDegree-plus-one)

Heights = Vec ℕ
Choices = Vec Bool
data Lex : ∀ {n} → Heights n → Heights n → Type₀ where
  smaller : ∀ {n a b} {xs ys : Heights n} → a < b → Lex (a ∷ xs) (b ∷ ys)
  later : ∀ {n a} {xs ys : Heights n} → Lex xs ys → Lex (a ∷ xs) (a ∷ ys)

bump : ℕ → Bool → ℕ
bump a false = a
bump a true = suc a

apply : ∀ {n} → Heights n → Choices n → Heights n
apply [] [] = []
apply (a ∷ xs) (b ∷ bs) = bump a b ∷ apply xs bs

cost : ∀ {n} → Heights n → Choices n → ℕ
cost [] [] = 0
cost (a ∷ xs) (false ∷ bs) = cost xs bs
cost (a ∷ xs) (true ∷ bs) = twoPower a + cost xs bs

-- Outside the chosen prefix all input heights are zero.
data Prefix : ∀ {n} → Heights n → Choices n → Type₀ where
  stop : ∀ {n} → Prefix (replicate {n = n} 0) (replicate false)
  take : ∀ {n} {xs : Heights n} {bs a} → Prefix xs bs → Prefix (a ∷ xs) (true ∷ bs)

private
  least : ∀ {n} {xs : Heights n} → Lex xs (replicate 0) → Empty.⊥
  least {zero} ()
  least {suc n} (smaller h) = ¬-<-zero h
  least {suc n} (later p) = least p

  bounded : ∀ a b e → a < b → bump a e < suc b
  bounded a b false p = ≤-suc p
  bounded a b true p = suc-≤-suc p

  unspent : ∀ {n} (xs : Heights n) (bs : Choices n) → cost xs bs ≡ 0 → bs ≡ replicate false
  unspent [] [] p = refl
  unspent (a ∷ xs) (false ∷ bs) p = cong (false ∷_) (unspent xs bs p)
  unspent (a ∷ xs) (true ∷ bs) p = Empty.rec (snotz (xiDegree-plus-one a ∙ m+n≡0→m≡0×n≡0 {m = twoPower a} {n = cost xs bs} p .fst))

inferior : ∀ {n} {xs ys : Heights n} {gs} → Prefix ys gs → Lex xs ys → (bs : Choices n) → Lex (apply xs bs) (apply ys gs)
inferior stop lt bs = Empty.rec (least lt)
inferior (take g) (smaller {a = a} {b = b} h) (e ∷ bs) = smaller (bounded a b e h)
inferior (take g) (later h) (false ∷ bs) = smaller ≤-refl
inferior (take g) (later h) (true ∷ bs) = later (inferior g h bs)

same-predecessor : ∀ {n} {xs : Heights n} {gs} → Prefix xs gs → (bs : Choices n) → cost xs bs ≡ cost xs gs
  → (bs ≡ gs) ⊎ Lex (apply xs bs) (apply xs gs)
same-predecessor (stop {n = n}) bs p = inl (unspent (replicate 0) bs (p ∙ none n))
  where
  none : ∀ m → cost (replicate {n = m} 0) (replicate false) ≡ 0
  none zero = refl
  none (suc m) = none m
same-predecessor (take g) (false ∷ bs) p = inr (smaller ≤-refl)
same-predecessor (take {a = a} g) (true ∷ bs) p with same-predecessor g bs (inj-m+ {m = twoPower a} p)
... | inl eq = inl (cong (true ∷_) eq)
... | inr lt = inr (later lt)
