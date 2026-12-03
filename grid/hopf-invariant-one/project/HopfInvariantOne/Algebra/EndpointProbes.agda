{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.EndpointProbes where

-- A row probe reads four specified arrows in the restricted alphabet.
-- Its value depends only on five additive natural-valued counts: the
-- number of rejected arrows and the multiplicities of the four probes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Bool.Base using (Bool; false; true; _and_; _⊕_)
open import Cubical.Data.Sigma using (_×_)
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I
import HopfInvariantOne.Algebra.EndpointCutRestriction as E

Four = E.Arrow × E.Arrow × E.Arrow × E.Arrow
bit : Bool → ℕ
bit false = 0
bit true = 1
nonzero : ℕ → Bool
nonzero zero = false
nonzero (suc n) = true
isZero : ℕ → Bool
isZero zero = true
isZero (suc n) = false
same : E.Arrow → E.Arrow → ℕ
same (a , b) (x , y) = bit ((a ≡ᵇ x) and (b ≡ᵇ y))

sum : {A : Type₀} → (A → ℕ) → List A → ℕ
sum f [] = 0
sum f (a ∷ l) = f a + sum f l
conjunction : Four → (E.Arrow → ℕ) → Bool
conjunction (a , b , c , d) f = nonzero (f a) and (nonzero (f b) and (nonzero (f c) and nonzero (f d)))
read : Four → E.Word → Bool
read probe w = conjunction probe (λ a → sum (same a) w)
parity : {A : Type₀} → (A → Bool) → List A → Bool
parity f [] = false
parity f (a ∷ l) = f a ⊕ parity f l

block : {A : Type₀} → Maybe A → ℕ
block nothing = 1
block (just _) = 0
test : E.Arrow → Maybe E.Arrow → ℕ
test a nothing = 0
test a (just b) = same a b
or-false : {A : Type₀} → (A → Bool) → Maybe A → Bool
or-false f nothing = false
or-false f (just a) = f a
read-sums : Four → ℕ → (E.Arrow → ℕ) → Bool
read-sums probe bad count = isZero bad and conjunction probe count

module Pullback {A : Type₀} (projection : A → Maybe E.Arrow) where
  bad : A → ℕ
  bad a = block (projection a)
  good : E.Arrow → A → ℕ
  good c a = test c (projection a)
  apply : Four → List A → Bool
  apply probe l = read-sums probe (sum bad l) (λ c → sum (good c) l)
  private
    Result : ℕ → (E.Arrow → ℕ) → Maybe E.Word → Type₀
    Result b f nothing = Σ[ k ∈ ℕ ] b ≡ suc k
    Result b f (just w) = (b ≡ 0) × ((c : E.Arrow) → f c ≡ sum (same c) w)
    step : (v : Maybe E.Arrow) (m : Maybe E.Word) (b : ℕ) (f : E.Arrow → ℕ) → Result b f m
      → Result (block v + b) (λ c → test c v + f c) (E.cons? v m)
    step nothing m b f h = b , refl
    step (just a) nothing b f h = h
    step (just a) (just w) b f (h , g) = h , (λ c → cong (same c a +_) (g c))
    counts : (l : List A) → Result (sum bad l) (λ c → sum (good c) l) (E.all? projection l)
    counts [] = refl , (λ _ → refl)
    counts (a ∷ l) = step (projection a) (E.all? projection l) (sum bad l) (λ c → sum (good c) l) (counts l)
  computes : (q : Four) (l : List A) → apply q l ≡ or-false (read q) (E.all? projection l)
  computes q l with E.all? projection l | counts l
  ... | nothing | k , h = cong (λ z → read-sums q z (λ c → sum (good c) l)) h
  ... | just w | h , g = cong₂ (read-sums q) h (funExt g)

private
  xor-false : (x : Bool) → false ⊕ x ≡ x
  xor-false false = refl
  xor-false true = refl
parity-cong : {A : Type₀} {f g : A → Bool} → ((a : A) → f a ≡ g a) → (l : List A) → parity f l ≡ parity g l
parity-cong h [] = refl
parity-cong h (a ∷ l) = cong₂ _⊕_ (h a) (parity-cong h l)
parity-prune : {A B : Type₀} (f : B → Bool) (g : A → Maybe B) (l : List A)
  → parity (λ a → or-false f (g a)) l ≡ parity f (I.prune g l)
parity-prune f g [] = refl
parity-prune f g (a ∷ l) with g a
... | nothing = xor-false _ ∙ parity-prune f g l
... | just b = cong (f b ⊕_) (parity-prune f g l)

module Restrict (k r : ℕ) where
  module G = E.Gap k r
  module P = Pullback G.project
  matrix : (q : Four) (w : E.Word) → parity (P.apply q) (E.cuts (map G.embed w)) ≡ parity (read q) (E.cuts w)
  matrix q w = parity-cong (P.computes q) (E.cuts (map G.embed w)) ∙ parity-prune (read q) (E.all? G.project) (E.cuts (map G.embed w)) ∙ cong (parity (read q)) (G.theorem w)
