{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdemRewriting where

-- A concrete terminating symbolic Adem reduction on all literal words.
-- The measure is length plus the sum of the exponents weighted by their
-- (zero-based) positions.  This decreases for each summand individually,
-- also for a rewrite arbitrarily deep under a prefix.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<; <→<ᵗ)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Induction.WellFounded using (Acc; acc)
open import HopfInvariantOne.Algebra.AdmissibleWords
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; half)
open import HopfInvariantOne.Algebra.LucasParity using (half-less-double; double-is-two-times)

cost : Word → ℕ
cost [] = 0
cost (a ∷ w) = suc (degree w + cost w)

data Redex : Word → Type where
  remove-zero : ∀ w → Redex (0 ∷ w)
  replace-pair : ∀ a b w → a < b + b → Redex (a ∷ b ∷ w)
  under : ∀ a {w} → Redex w → Redex (a ∷ w)

scan : ∀ w → Admissible w ⊎ Redex w
scan [] = inl tt
scan (zero ∷ w) = inr (remove-zero w)
scan (suc a ∷ []) = inl (zero-<suc , tt , tt)
scan (suc a ∷ b ∷ w) with splitℕ-≤ (b + b) (suc a) | scan (b ∷ w)
... | inl fit | inl good = inl (zero-<suc , fit , good)
... | inl fit | inr bad = inr (under (suc a) bad)
... | inr bad | _ = inr (replace-pair (suc a) b w bad)

Branch : ∀ {w} → Redex w → Type
Branch (remove-zero w) = Unit
Branch (replace-pair a b w p) = Σ[ j ∈ ℕ ] j < suc (half a)
Branch (under a r) = Branch r

next-word : ∀ {w} (r : Redex w) → Branch r → Word
next-word (remove-zero w) _ = w
next-word (replace-pair a b w p) (j , _) = ((a + b) ∸ j) ∷ j ∷ w
next-word (under a r) k = a ∷ next-word r k

double-sum : ∀ b → b + b ≡ 2 · b
double-sum b = cong (b +_) (sym (+-zero b))

branch-smaller : ∀ {a b j} → a < b + b → j < suc (half a) → j < b
branch-smaller {a} {b} {j} p q = ≤<-trans (pred-≤-pred q)
  (<ᵗ→< {n = half a} {m = b} (half-less-double a b
    (<→<ᵗ {n = a} {m = doubleℕ b}
      (subst (a <_) (double-sum b ∙ sym (double-is-two-times b)) p))))

next-degree : ∀ {w} (r : Redex w) k → degree (next-word r k) ≡ degree w
next-degree (remove-zero w) _ = refl
next-degree (replace-pair a b w p) (j , q) =
  +-assoc _ j (degree w)
  ∙ cong (_+ degree w) (≤-∸-+-cancel (≤-trans (<-weaken (branch-smaller {a = a} {b = b} {j = j} p q)) (≤SumRight {n = b} {k = a})))
  ∙ sym (+-assoc a b (degree w))
next-degree (under a r) k = cong (a +_) (next-degree r k)

next-cost : ∀ {w} (r : Redex w) k → cost (next-word r k) < cost w
next-cost (remove-zero w) _ = suc-≤-suc ≤SumRight
next-cost (replace-pair a b w p) (j , q) =
  suc-≤-suc (<-+ʳ {k = cost (b ∷ w)} (<-+ʳ {k = degree w} (branch-smaller {a = a} {b = b} {j = j} p q)))
next-cost (under a {w} r) k =
  suc-≤-suc (subst (λ d → d + cost (next-word r k) < degree w + cost w)
    (sym (next-degree r k)) (<-+ˡ {k = degree w} (next-cost r k)))

data Reduction (w : Word) : Type where
  irreducible : Admissible w → Reduction w
  reduce-at : (r : Redex w) → ((k : Branch r) → Reduction (next-word r k)) → Reduction w

reduce-accessible : ∀ w → Acc _<_ (cost w) → Reduction w
reduce-accessible w (acc below) with scan w
... | inl good = irreducible good
... | inr r = reduce-at r (λ k → reduce-accessible (next-word r k)
                                  (below (cost (next-word r k)) (next-cost r k)))

reduce : ∀ w → Reduction w
reduce w = reduce-accessible w (<-wellfounded (cost w))

-- Explicit finite sums.  Leaves carry actual admissible words in the
-- specified degree.  Repeated summands are allowed (F₂ handles cancellation).
data Combination (A : Type) : Type where
  zero-sum : Combination A
  single : A → Combination A
  _⊞_ : Combination A → Combination A → Combination A

bind : ∀ {A B} → Combination A → (A → Combination B) → Combination B
bind zero-sum f = zero-sum
bind (single a) f = f a
bind (s ⊞ t) f = bind s f ⊞ bind t f

select : ∀ {A} → Bool → A → Combination A
select false x = zero-sum
select true x = single x

enumerate : ∀ {A} (n : ℕ) → ((j : ℕ) → j < n → Combination A) → Combination A
enumerate zero f = zero-sum
enumerate (suc n) f = f n <-suc ⊞ enumerate n (λ j p → f j (≤-suc p))

coefficient : ℕ → ℕ → ℕ → Bool
coefficient a b j = choose₂ (b ∸ suc j) (a ∸ (2 · j))

summands : ∀ {w} (r : Redex w) → Combination (Branch r)
summands (remove-zero w) = single tt
summands (replace-pair a b w p) = enumerate (suc (half a)) (λ j q → select (coefficient a b j) (j , q))
summands (under a r) = summands r

BasisWord : ℕ → Type
BasisWord d = Σ[ w ∈ Word ] Admissible w × (degree w ≡ d)

read-reduction : ∀ {w} → Reduction w → (d : ℕ) → degree w ≡ d → Combination (BasisWord d)
read-reduction {w} (irreducible good) d same = single (w , good , same)
read-reduction (reduce-at r children) d same =
  bind (summands r) (λ k → read-reduction (children k) d (next-degree r k ∙ same))

admissible-expansion : (w : Word) → Combination (BasisWord (degree w))
admissible-expansion w = read-reduction (reduce w) (degree w) refl
