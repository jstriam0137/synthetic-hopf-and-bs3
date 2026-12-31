{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodBasisCoverage where

-- Correctness of the bounded traversal. The generator and word
-- enumerations cover every admissible basis vector, including the unit.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; Bool→Type; Bool→Type×; if_then_else_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _∸_; _<ᵇ_; _≡ᵇ_; ≡ᵇ→≡; +-comm; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<; <→<ᵗ)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Fits)
open import HopfInvariantOne.Algebra.BooleanReflection using (half)
open import SteenrodChains

True = Bool→Type

holds : {b : Bool} → b ≡ true → True b
holds p = subst True (sym p) tt

Valid : Profile → ℕ → Key → Type
Valid P u t = (index t < count P) × (weight P t ≡ u)

Basic : Profile → ℕ → Key → Type
Basic P u t = Valid P u t × Admissible (label t)

valid : (P : Profile) (u : ℕ) (k : Key) → True (good P u k) → Valid P u k
valid P u (i # w) p = <ᵗ→< (fst h) , ≡ᵇ→≡ (snd h)
  where h = Bool→Type× (i <ᵇ count P) ((shift P i + degree w) ≡ᵇ u) p

private
  fit : (a : ℕ) (w : Word) → True (fits a w) → Fits a w
  fit a [] p = tt
  fit a (b ∷ v) p = pred-≤-pred (<ᵗ→< p)

admissible-sound : (w : Word) → True (admissible w) → Admissible w
admissible-sound [] p = tt
admissible-sound (a ∷ w) p = <ᵗ→< (fst h) , fit a w (fst h′) , admissible-sound w (snd h′)
  where
  open import Cubical.Data.Bool.Base using (_and_)
  h = Bool→Type× (0 <ᵇ a) (fits a w and admissible w) p
  h′ = Bool→Type× (fits a w) (admissible w) (snd h)

basic : (P : Profile) (u : ℕ) (k : Key) → True (basis P u k) → Basic P u k
basic P u k p = valid P u k (fst h) , admissible-sound (label k) (snd h)
  where h = Bool→Type× (good P u k) (admissible (label k)) p

entries : (n : ℕ) (f : ℕ → Bool) → True (underBound n f) → (i : ℕ) → i < n → True (f i)
entries zero f t i h = Empty.rec (¬-<-zero h)
entries (suc n) f t i h with ≤-split (pred-≤-pred h) | Bool→Type× (f n) (underBound n f) t
... | inl a | _ , b = entries n f b i a
... | inr e | a , _ = subst (λ j → True (f j)) (sym e) a

private
  head : ℕ → Word → Type
  head a [] = Unit
  head a (b ∷ w) = b ≤ a

  decrease : {a b d : ℕ} → a + b ≤ d → b ≤ d ∸ a
  decrease {a} {b} {d} h = ≤-+-cancelʳ {k = a} (subst (b + a ≤_)
    (sym (≤-∸-+-cancel (≤-trans ≤SumLeft h))) (subst (_≤ d) (+-comm a b) h))

  half-lemma : (a b : ℕ) → b + b ≤ a → b ≤ half a
  half-lemma a zero h = zero-≤
  half-lemma zero (suc b) h = Empty.rec (¬-<-zero h)
  half-lemma (suc zero) (suc b) h =
    Empty.rec (¬-<-zero (pred-≤-pred (subst (_≤ 1) (cong suc (+-suc b b)) h)))
  half-lemma (suc (suc a)) (suc b) h = suc-≤-suc
    (half-lemma a b (pred-≤-pred (pred-≤-pred (subst (_≤ 2 + a) (cong suc (+-suc b b)) h))))

  next-cap : (a : ℕ) (w : Word) → Fits a w → head (half a) w
  next-cap a [] p = tt
  next-cap a (b ∷ v) p = half-lemma a b p

  when : (x y : Bool) → True x → True (if x then y else true) → True y
  when true y p h = h
  when false y () h

  words : (m a d : ℕ) (f : Word → Bool) → True (onWords m a d f) →
    (w : Word) → Admissible w → head a w → degree w ≤ d → d ≤ m → True (f w)
  words zero a d f p [] _ _ _ _ = p
  words zero a d f p (b ∷ w) (q , _) _ t u = Empty.rec (¬-<-zero
    (≤-trans q (≤-trans ≤SumLeft (≤-trans t u))))
  words (suc m) a d f p w v r t u with Bool→Type× (f []) (underBound a (λ j →
    if j <ᵇ d then onWords m (half (suc j)) (d ∸ suc j) (λ l → f (suc j ∷ l)) else true)) p
  words (suc m) a d f p [] v r t u | l , _ = l
  words (suc m) a d f p (zero ∷ w) (q , _) r t u | _ = Empty.rec (¬-<-zero q)
  words (suc m) a d f p (suc b ∷ w) v r t u | _ , z =
    words m (half (suc b)) (d ∸ suc b) (λ l → f (suc b ∷ l))
      (when (b <ᵇ d) (row b) (<→<ᵗ {n = b} {m = d} (≤-trans ≤SumLeft t)) (entries a branch z b r))
      w (snd (snd v)) (next-cap (suc b) w (fst (snd v))) (decrease t)
      (≤-trans (≤-∸-≤ d (suc m) (suc b) u) (∸-≤ m b))
    where
    row = λ (j : ℕ) → onWords m (half (suc j)) (d ∸ suc j) (λ l → f (suc j ∷ l))
    branch = λ (j : ℕ) → if j <ᵇ d then row j else true

  first : (w : Word) (d : ℕ) → degree w ≤ d → head d w
  first [] d h = tt
  first (b ∷ v) d h = ≤-trans ≤SumLeft h

covers : (P : Profile) (D : ℕ) (f : Key → Bool) → True (check P D f) →
  (u : ℕ) → u ≤ D → (k : Key) → Basic P u k → True (f k)
covers P D f p u h (i # w) ((r , q) , a) =
  words d d d (λ l → f (i # l))
    (when (shift P i <ᵇ suc D) (row i) (<→<ᵗ {n = shift P i} {m = suc D} (suc-≤-suc (≤-trans ≤SumLeft t)))
      (entries (count P) branch p i r))
    w a (first w d (decrease t)) (decrease t) ≤-refl
  where
  d = D ∸ shift P i
  t : shift P i + degree w ≤ D
  t = subst (_≤ D) (sym q) h
  row = λ (j : ℕ) → let b = D ∸ shift P j in onWords b b b (λ l → f (j # l))
  branch = λ (j : ℕ) → if shift P j <ᵇ suc D then row j else true
