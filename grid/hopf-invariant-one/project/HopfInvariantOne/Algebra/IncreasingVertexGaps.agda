{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.IncreasingVertexGaps where

-- Inserting a gap in the ordered vertices, then deleting the newly
-- inserted vertices from a full open interval, recovers that exact
-- interval in its original order. This is uniform in gap size.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.List.Base using (List; []; _∷_; map; _++_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)

bind : {A B : Type₀} → Maybe A → (A → Maybe B) → Maybe B
bind nothing f = nothing
bind (just x) f = f x

put : {A : Type₀} → Maybe A → List A → List A
put nothing l = l
put (just a) l = a ∷ l

prune : {A B : Type₀} → (A → Maybe B) → List A → List B
prune f [] = []
prune f (a ∷ l) = put (f a) (prune f l)

prune-cong : {A B : Type₀} {f g : A → Maybe B} → ((a : A) → f a ≡ g a) → (l : List A) → prune f l ≡ prune g l
prune-cong h [] = refl
prune-cong h (a ∷ l) = cong₂ put (h a) (prune-cong h l)
prune-map : {A B C : Type₀} (f : B → Maybe C) (g : A → B) (l : List A) → prune f (map g l) ≡ prune (λ a → f (g a)) l
prune-map f g [] = refl
prune-map f g (a ∷ l) = cong (put (f (g a))) (prune-map f g l)
map-prune : {A B C : Type₀} (g : B → C) (f : A → Maybe B) (l : List A)
  → map g (prune f l) ≡ prune (λ a → map-Maybe g (f a)) l
map-prune g f [] = refl
map-prune g f (a ∷ l) with f a
... | nothing = map-prune g f l
... | just x = cong (g x ∷_) (map-prune g f l)
prune-just : {A : Type₀} (l : List A) → prune just l ≡ l
prune-just [] = refl
prune-just (a ∷ l) = cong (a ∷_) (prune-just l)
prune-bind : {A B C : Type₀} (f : A → Maybe B) (g : B → Maybe C) (l : List A)
  → prune (λ a → bind (f a) g) l ≡ prune g (prune f l)
prune-bind f g [] = refl
prune-bind f g (a ∷ l) with f a
... | nothing = prune-bind f g l
... | just x = cong (put (g x)) (prune-bind f g l)
prune-append : {A B : Type₀} (f : A → Maybe B) (l k : List A) → prune f (l ++ k) ≡ prune f l ++ prune f k
prune-append f [] k = refl
prune-append f (a ∷ l) k with f a
... | nothing = prune-append f l k
... | just x = cong (x ∷_) (prune-append f l k)

-- The ascending list [0,…,n−1] and the strict interval a<c<b.
below : ℕ → List ℕ
below zero = []
below (suc n) = 0 ∷ map suc (below n)
inside : ℕ → ℕ → List ℕ
inside a zero = []
inside zero (suc b) = map suc (below b)
inside (suc a) (suc b) = map suc (inside a b)

raise : ℕ → ℕ → ℕ
raise zero a = suc a
raise (suc k) zero = 0
raise (suc k) (suc a) = suc (raise k a)
lower : ℕ → ℕ → Maybe ℕ
lower zero zero = nothing
lower zero (suc a) = just a
lower (suc k) zero = just 0
lower (suc k) (suc a) = map-Maybe suc (lower k a)
section : (k a : ℕ) → lower k (raise k a) ≡ just a
section zero a = refl
section (suc k) zero = refl
section (suc k) (suc a) = cong (map-Maybe suc) (section k a)

private
  begin : (l : List ℕ) → prune (lower 0) (map suc l) ≡ l
  begin l = prune-map (lower 0) suc l ∙ prune-just l
  shifted : (k : ℕ) (l : List ℕ) → prune (lower (suc k)) (map suc l) ≡ map suc (prune (lower k) l)
  shifted k l = prune-map (lower (suc k)) suc l ∙ sym (map-prune suc (lower k) l)
below-raised : (k b : ℕ) → prune (lower k) (below (raise k b)) ≡ below b
below-raised zero b = begin (below b)
below-raised (suc k) zero = refl
below-raised (suc k) (suc b) = cong (0 ∷_) (shifted k (below (raise k b)) ∙ cong (map suc) (below-raised k b))
inside-raised : (k a b : ℕ) → prune (lower k) (inside (raise k a) (raise k b)) ≡ inside a b
inside-raised zero a b = begin (inside a b)
inside-raised (suc k) a zero = refl
inside-raised (suc k) zero (suc b) = shifted k (below (raise k b)) ∙ cong (map suc) (below-raised k b)
inside-raised (suc k) (suc a) (suc b) = shifted k (inside (raise k a) (raise k b)) ∙ cong (map suc) (inside-raised k a b)

module Gap (k : ℕ) where
  embed : ℕ → ℕ → ℕ
  embed zero a = a
  embed (suc r) a = raise k (embed r a)
  project : ℕ → ℕ → Maybe ℕ
  project zero a = just a
  project (suc r) a = bind (lower k a) (project r)
  retract : (r a : ℕ) → project r (embed r a) ≡ just a
  retract zero a = refl
  retract (suc r) a = cong (λ v → bind v (project r)) (section k (embed r a)) ∙ retract r a
  interval : (r a b : ℕ) → prune (project r) (inside (embed r a) (embed r b)) ≡ inside a b
  interval zero a b = prune-just (inside a b)
  interval (suc r) a b = prune-bind (lower k) (project r) (inside (embed (suc r) a) (embed (suc r) b))
    ∙ cong (prune (project r)) (inside-raised k (embed r a) (embed r b)) ∙ interval r a b
