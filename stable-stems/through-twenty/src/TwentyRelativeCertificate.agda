{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeCertificate where

-- A small change of coordinates in the resolution. After deleting m,
-- the modified evaluation still covers all degree-64 words. The new
-- row in degree 63 feeds the same relation one stage higher.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; _and_; if_then_else_)
open import Cubical.Data.Nat using (ℕ; _≡ᵇ_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import SteenrodChains
open import SteenrodBasisCoverage
open import StableProfiles using (P3; R3)
open import TwentyRelativeDomain using (P; Q; R; test)

Rows₀ : Bool → Rows
Rows₀ l 5 = (5 # (2 ∷ 1 ∷ [])) ∷ []
Rows₀ l 6 = if l then (6 # []) ∷ (5 # (1 ∷ [])) ∷ [] else (6 # []) ∷ []
Rows₀ l 9 = (5 # (4 ∷ [])) ∷ []
Rows₀ l i = (i # []) ∷ []

private
  pick : Bool → Matrix
  pick l (5 # (4 ∷ [])) = (9 # []) ∷ []
  pick l (5 # (3 ∷ 1 ∷ [])) = (5 # (1 ∷ [])) ∷ []
  pick true (6 # (3 ∷ [])) = (6 # (3 ∷ [])) ∷ (5 # (1 ∷ [])) ∷ []
  pick l t = t ∷ []

  reads : Bool → Key → Bool
  reads l t = if weight P3 t ≡ᵇ 21
     then all (good P 21) (pick l t) and isEmpty (parity (t ∷ apply (column (Rows₀ l)) (pick l t)))
     else true

module Fixed (l : Bool) where
  row = Rows₀ l
  section = pick l
  private
    verified : (b : Bool) → check P3 21 (reads b) ≡ true
    verified false = refl
    verified true = refl

    ok : (i : ℕ) → Bool
    ok i = all (good P3 (shift P i)) (row i)
    grading : (b : Bool) → underBound 10 (λ i → all (good P3 (shift P i)) (Rows₀ b i)) ≡ true
    grading false = refl
    grading true = refl

  abstract
    graded : (i : ℕ) → i < count P → True (all (good P3 (shift P i)) (row i))
    graded = entries 10 ok (holds (grading l))

    onto : (t : Key) → Basic P3 21 t →
      True (all (good P 21) (section t) and isEmpty (parity (t ∷ apply (column row) (section t))))
    onto t h = subst (λ u → True (if u ≡ᵇ 21
       then all (good P 21) (section t) and isEmpty (parity (t ∷ apply (column row) (section t))) else true))
      (snd (fst h)) (covers P3 21 (reads l) (holds (verified l)) 21 (0 , refl) t h)

  outgoing : ℕ → Chain
  outgoing i = apply (column row) (R i)

  Cycle : ℕ → Type
  Cycle i = True (all (good P3 (shift Q i)) (outgoing i)) ×
    True (isEmpty (parity (apply (column R3) (outgoing i))))

abstract
  cycles : (l : Bool) (i : Fin 6) → Fixed.Cycle l (fst i)
  cycles false (0 , _) = tt , tt
  cycles false (1 , _) = tt , tt
  cycles false (2 , _) = tt , tt
  cycles false (3 , _) = tt , tt
  cycles false (4 , _) = tt , tt
  cycles false (5 , _) = tt , tt
  cycles true (0 , _) = tt , tt
  cycles true (1 , _) = tt , tt
  cycles true (2 , _) = tt , tt
  cycles true (3 , _) = tt , tt
  cycles true (4 , _) = tt , tt

  cycles true (5 , _) = tt , tt

  row-shape : (i : ℕ) → i < count Q → True (all (good P (shift Q i)) (R i))
  row-shape = entries 6 (λ i → all (good P (shift Q i)) (R i)) tt

  row-test : True (isEmpty (parity (apply (column R) test)))
  row-test = tt
